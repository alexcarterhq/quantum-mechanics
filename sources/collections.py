"""Replay the reviewed quantum physics PDFs from four pinned GitHub collections."""

from __future__ import annotations

import argparse
import csv
import json
import re
import sqlite3
import subprocess
from contextlib import closing
from datetime import date
from pathlib import Path
from urllib.parse import quote

from literature import catalog
from literature.documents import index_text
from . import pinned_pdf, rendered, stamped
from .rendered import fingerprint

MANIFEST = Path(__file__).with_suffix(".tsv")
HEADER = ["file", "id", "version", "identity", "bytes", "sha256"]
KEY = "collection/"
PINS = {
    "ptl": ("Quantum-Algorithm-Papers", "6a41db09af7b33d5729a9af3141f9ca3596ee8db"),
    "quc": ("Most-Cited-Papers-Quantum-Computers", "a98d8869180038956dbc7f6bcf4c8c573be6cb80"),
    "q": ("Quantum-Annealing-Papers", "ebb81c6ec30590ff4c7461742845f113e4c4f7b5"),
    "qml": ("Quantum-ML-Papers", "871fa6e646b169441e629e94cd50a1432b75703d"),
}
MAX_BYTES = 10 * 1024 * 1024
RIGHTS = "Public research copy. Rights and version-specific terms remain with the source."


def repository(name: str) -> tuple[str, str]:
    match = re.fullmatch(r"([a-z]+)\([1-9]\d{0,2}\)\.pdf", name)
    if not match or match[1] not in PINS:
        raise ValueError(f"invalid collection file {name}")
    repo, revision = PINS[match[1]]
    return "manjunath5496/" + repo, revision


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    hashes = {row["sha256"] for row in stamped.read_manifest(include_skipped=True)}
    hashes.update(row["sha256"] for rows in rendered.read_manifest(include_skipped=True).values()
                  for row in rows)
    names, ids, entries = set(), set(), []
    with path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid collections header")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError("invalid collections row")
            name, ident, version = row["file"], row["id"], row["version"]
            repository(name)
            if name in names or ident in ids or row["sha256"] in hashes:
                raise ValueError(f"duplicate file, arXiv ID or PDF digest for {name}")
            if (catalog.normalize_id(ident) != (ident, "") or
                    row["identity"] not in {"stamp", "title-author", "abstract"} or
                    (row["identity"] == "stamp") != bool(version) or
                    version and not re.fullmatch(r"v[1-9]\d*", version)):
                raise ValueError(f"invalid identity or version for {name}")
            if not (re.fullmatch(r"[a-f0-9]{64}", row["sha256"]) and
                    0 < int(row["bytes"]) <= MAX_BYTES):
                raise ValueError(f"invalid checksum or size for {name}")
            hashes.add(row["sha256"])
            names.add(name)
            ids.add(ident)
            entries.append(row)
    if not entries:
        raise ValueError("empty collections manifest")
    return entries


def evidence(text: str, paper: dict) -> tuple[str, str]:
    """Reject contradictory stamps even when the first page contains a matching title."""
    stamps = list(stamped.STAMP.finditer(text))
    if stamps:
        matches = {catalog.normalize_id(m[1]) for m in stamps}
        if len(matches) != 1 or next(iter(matches))[0] != paper["id"]:
            raise ValueError("conflicting arXiv stamp")
        for match in stamps:
            if text[text.rfind("\n", 0, match.start()) + 1:match.start()].strip():
                continue  # An inline reference is not a page stamp.
            day, month, year = re.search(r"(\d{1,2})\s*([a-z]{3})\s*(\d{4})$", match[0], re.I).groups()
            months = "jan feb mar apr may jun jul aug sep oct nov dec".split()
            date(int(year), months.index(month.lower()) + 1, int(day))
            return catalog.normalize_id(match[1])[1], "stamp"
        raise ValueError("inline arXiv citation without a page stamp")
    abstract = fingerprint(paper.get("abstract", ""))
    if len(abstract) >= 120 and abstract in fingerprint(text):
        return "", "abstract"
    title = fingerprint(paper["title"])
    head = fingerprint(text[:1500])
    if len(title) >= 30 and 0 <= head.find(title) < 400:
        byline = head.partition(title)[2][:400]
        authors = paper.get("authors", [])
        if isinstance(authors, str):
            authors = authors.split(",")
        for author in authors:
            if (len(author.split()) >= 2 and len(fingerprint(author)) >= 8
                    and fingerprint(author) in byline):
                return "", "title-author"
    raise ValueError(f"insufficient first-page evidence for {paper['id']}")


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    return pinned_pdf.acquire(root, row, fetch, repository(row["file"]), MAX_BYTES)


def installed(con: sqlite3.Connection, row: dict) -> bool:
    repo, revision = repository(row["file"])
    url = f"https://github.com/{repo}/blob/{revision}/{quote(row['file'])}"
    docs = con.execute("""SELECT revision,d.sha256,paper,f.path,f.sha256,d.url
        FROM documents d JOIN files f USING(source)
        JOIN papers a ON a.id=d.paper
        WHERE source=? AND d.kind='paper' AND f.format='pdf'
          AND a.deleted=0 AND d.title=a.title
          AND EXISTS (SELECT 1 FROM passages p WHERE p.source=d.source AND p.path=f.path)""",
        (KEY + row["id"],))
    return [tuple(r) for r in docs] == [
        (revision, rendered.edition([row]), row["id"], row["file"], row["sha256"], url)]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    name, ident = row["file"], row["id"]
    repo, revision = repository(name)
    paper = catalog.get_article(con, ident)
    if paper["deleted"]:
        raise ValueError(f"inactive paper {ident}")
    data = acquire(root, row, fetch)
    page = subprocess.run(["pdftotext", "-f", "1", "-l", "1", "-enc", "UTF-8", "-", "-"],
                          input=data, capture_output=True, check=True, timeout=60).stdout
    if evidence(page.decode("utf-8"), paper) != (row["version"], row["identity"]):
        raise ValueError(f"unexpected identity evidence for {name}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"missing or mismatched installation for {name}")
    with con:
        index_text(con, iter([(name, "pdf", data)]), source=KEY + ident,
                   title=paper["title"], kind="paper", license=RIGHTS, arxiv=ident,
                   url=f"https://github.com/{repo}/blob/{revision}/{quote(name)}", revision=revision)
        if not installed(con, row):
            raise ValueError(f"incomplete parse for {name}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "reading")
    parser.add_argument("--only", nargs="+", help="restrict to these unversioned arXiv IDs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fetch", action="store_true", help="fetch missing PDFs")
    mode.add_argument("--check", action="store_true", help="verify local files and index read-only")
    mode.add_argument("--force", action="store_true", help="re-index the cached editions")
    args = parser.parse_args()
    rows = read_manifest()
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error("unknown collection ID")
        rows = [r for r in rows if r["id"] in args.only]
    added = 0
    connect = catalog.readonly if args.check else catalog.connect
    with closing(connect(args.db)) as con:
        for row in rows:
            added += add(con, args.cache / "collections", row, args.force,
                         fetch=args.fetch, check=args.check)
    print(json.dumps(dict(verified=len(rows), imported=added)))


if __name__ == "__main__":
    main()
