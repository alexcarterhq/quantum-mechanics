"""Recheck human-reviewed citation proposals without modifying citation edges."""

import argparse
import csv
import hashlib
import json
import lzma
import sqlite3
from collections import defaultdict
from contextlib import ExitStack, closing
from pathlib import Path

from . import catalog, snapshot
from .documents import ARXIV_CITATION, citation_id


def check_comment(item: dict) -> None:
    # Valentini's prospective volume and editors appear only in the raw comments.
    shard = next(s for s in snapshot.read_manifest() if s.name == "quant-ph.tsv.xz")
    if hashlib.sha256(shard.path.read_bytes()).hexdigest() != shard.checksum:
        raise ValueError("quant-ph metadata checksum mismatch")
    with lzma.open(shard.path, "rt", encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if (row["title"] == item["title"]
                    and catalog.geiger_id(row["arxiv_id"]) == item["proposed_id"]
                    and item["geiger_comment_contains"] in " ".join(row["comments"].split())):
                return
    raise ValueError(f"unconfirmed volume attribution for {item['proposed_id']}")


def occurrences(con: sqlite3.Connection, metadata: sqlite3.Connection) -> tuple[dict, int]:
    """Recover repeated spellings collapsed by the citation table's primary key."""
    found = {}
    covered = 0
    for source, path, locator, ident in con.execute("""
        SELECT source,path,locator,paper FROM citations c
        WHERE NOT EXISTS(SELECT 1 FROM papers a WHERE a.id=c.paper AND a.deleted=0)
    """):
        if metadata is not con and metadata.execute(
            "SELECT 1 FROM papers WHERE id=? AND deleted=0", (citation_id(metadata, ident),)
        ).fetchone():
            covered += 1
            continue
        key = source, path, locator
        digest, text = con.execute("""SELECT sha256,content FROM files JOIN passages USING(source,path)
                                      WHERE source=? AND path=? AND locator=?""", key).fetchone()
        previous = ordinal = 0
        for match in ARXIV_CITATION.finditer(text):
            start, previous = previous, match.end()
            if match["id"] != ident:
                continue
            ordinal += 1
            prefix = " ".join(text[start:match.start()].split())
            found[(*key, ident, ordinal)] = digest, match[0], prefix
        if not ordinal:
            # Preserve unrecognized local edges as outside the review.
            found[(*key, ident, 1)] = digest, None, ""
    return found, covered


def review(con: sqlite3.Connection, proposals: list[dict], *,
           metadata: sqlite3.Connection | None = None) -> dict:
    """Check only loaded editions and leave extra local references outside the review."""
    if metadata is None:
        metadata = con
    unresolved, covered = occurrences(con, metadata)
    identifiers = {key[3] for key in unresolved}
    locations = {key[:4] for key in unresolved}
    sources = {row[0] for row in con.execute("SELECT source FROM documents")}
    targets = defaultdict(set)
    comments = set()
    total = len(unresolved)
    absent = 0
    for item in proposals:
        if item["source"] not in sources:
            absent += 1
            continue
        raw, target = item["verbatim"], item["proposed_id"]
        match = ARXIV_CITATION.fullmatch(raw)
        source = (item["source"], item["path"])
        key = (*source, item["locator"], match["id"] if match else None, item.get("ordinal", 1))
        digest, spelling, before = unresolved.pop(key, (None, None, ""))
        if digest != item["sha256"] or spelling != raw:
            raise ValueError(f"missing, changed or already reviewed occurrence: {raw}")
        if "reference" in item:
            # An ordinal alone is insufficient. Check the bibliography label and
            # title in the text immediately preceding this particular mention.
            start = before.rfind(item["reference"])
            detail = item.get("reference_detail", item["title"])
            if start < 0 or detail.casefold() not in before[start:].casefold():
                raise ValueError(f"wrong bibliography entry for {raw} at {item['locator']}")
        if "context" in item:
            locator, phrase = item["context"]
            row = con.execute("SELECT content FROM passages WHERE source=? AND path=? AND locator=?",
                              (*source, locator)).fetchone()
            if row is None or phrase not in " ".join(row[0].split()):
                raise ValueError(f"missing citation context: {raw}")
        elif "reference" not in item:
            raise ValueError(f"no source evidence for {raw}")
        paper = catalog.get_article(metadata, target)
        authors = paper.get("authors", [])
        if isinstance(authors, str):
            authors = [name.strip() for name in authors.split(",")]
        if (paper["deleted"] or paper["id"] != target or paper["title"] != item["title"]
                or authors != item["authors"] or item["abstract_contains"] not in paper["abstract"]
                or ("updated" in item and paper.get("updated") != item["updated"])):
            raise ValueError(f"metadata mismatch: {target}")
        if "geiger_comment_contains" in item:
            comment = target, item["geiger_comment_contains"]
            if comment not in comments:
                check_comment(item)
                comments.add(comment)
        witness = item.get("corroboration")
        if witness and witness["source"] in sources:
            row = con.execute("""SELECT f.sha256 FROM citations c JOIN files f USING(source,path)
                WHERE c.source=? AND c.path=? AND c.locator=? AND c.paper=?""",
                (witness["source"], witness["path"], witness["locator"], target)).fetchone()
            if row is None or row[0] != witness["sha256"]:
                raise ValueError(f"missing corroborating citation for {target}")
        targets[key[3]].add(target)
    return {"unresolved_identifiers": len(identifiers), "unresolved_locations": len(locations),
            "unresolved_occurrences": total, "reviewed": total - len(unresolved),
            "proposed_articles": len(set().union(*targets.values())),
            "ambiguous_identifiers": sorted(k for k, v in targets.items() if len(v) > 1),
            "outside_review": len(unresolved), "not_loaded": absent,
            "covered_by_supplemental_metadata": covered, "applied": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--metadata-db", type=Path,
                        help="full metadata catalog if --db contains a subset of papers")
    args = parser.parse_args()
    entries = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf-8"))
    with ExitStack() as stack:
        db = stack.enter_context(closing(catalog.readonly(args.db)))
        meta = stack.enter_context(closing(catalog.readonly(args.metadata_db))) if args.metadata_db else db
        print(json.dumps(review(db, entries, metadata=meta), indent=2))
