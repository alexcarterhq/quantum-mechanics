"""Replay Scientific Reports editions tied to arXiv records by bibliographic evidence.

These are published papers, so never claim an arXiv version for them.
No DOI on its own identifies the corresponding preprint in this index.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import sqlite3
import subprocess
import unicodedata
from contextlib import closing
from pathlib import Path

from literature import catalog
from literature.documents import index_text
from . import pinned_pdf, reformatted, rendered

KEY = "journal/"
PINS = {
    "559": ("manjunath5496/559-Quantum-Physics-Articles", "30250b374b85b0fc1e78854081c13a6d671f7fbf"),
    "999": ("manjunath5496/999-Quantum-Physics-Articles", "6be8c6edf58c397d8c643710796bf0df2394f1f7"),
}
MANIFEST = Path(__file__).with_suffix(".tsv")
HEADER = ["repo", "file", "doi", "id", "identity", "bytes", "blob", "sha256"]
MAX_BYTES = 35 * 1024 * 1024
RIGHTS = ("Open journal article. Check the license and third-party credit lines "
          "in the published edition before reuse.")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    rows, filenames, ids, digests = [], set(), set(), set()
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid journal header")
        for row in reader:
            if None in row or not all(row.values()):
                raise ValueError("malformed journal record")
            name, ident = row["file"], row["id"]
            if row["repo"] not in PINS or not re.fullmatch(
                    r"(srep\d{5}|s41598-\d{3}-\d{4,5}-[0-9wxyz])[.]pdf", name):
                raise ValueError(f"invalid journal locator {name}")
            if (name in filenames or ident in ids or row["sha256"] in digests or
                    row["doi"] != "10.1038/" + name[:-4] or
                    catalog.normalize_id(ident) != (ident, "") or
                    row["identity"] not in {"title-abstract", "title-authors", "abstract-authors"} or
                    not re.fullmatch(r"[0-9a-f]{40}", row["blob"]) or
                    not re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) or
                    not 0 < int(row["bytes"]) <= MAX_BYTES):
                raise ValueError(f"duplicate or invalid journal record {name}")
            filenames.add(name)
            ids.add(ident)
            digests.add(row["sha256"])
            rows.append(row)
    if not rows:
        raise ValueError("empty journal inventory")
    return rows


def _letters(text: str) -> list[str]:
    norm = unicodedata.normalize("NFKD", text.casefold())
    return re.findall(r"[a-z]+", "".join(ch for ch in norm if not unicodedata.combining(ch)))


def identity(page: str, doi: str, article: dict) -> str:
    """Require the printed DOI and at least two independent bibliographic checks."""
    # Preserve the boundary before a footer's page number. Joining every
    # whitespace-separated token would turn "...srep00034\n\n1" into a new ID.
    pattern = r"(?<![0-9])10[.]1038/\s*(?:srep\d{5}|s41598-\d{3}-\d{4,5}-[a-z0-9])(?![a-z0-9])"
    tokens = {re.sub(r"\s+", "", x) for x in re.findall(pattern, page.casefold())}
    if doi.casefold() not in tokens:
        raise ValueError("journal DOI absent")
    key = rendered.fingerprint(article["title"])
    front = rendered.fingerprint(page[:2500])
    title = len(key) >= 24 and 0 <= front.find(key) <= 400
    abstract = reformatted.abstract_match(article.get("abstract", ""),
                                         reformatted.normalize(page[:4500]))
    if title and abstract:
        return "title-abstract"
    names = article["authors"]
    if isinstance(names, str):
        names = names.split(",")
    surnames = {word[-1] for name in names if (word := _letters(name)) and len(word[-1]) >= 3}
    # A title sometimes changes between preprint and publication. Accept such a
    # match only with a long abstract match, two names and title words near
    # the top of the page. Never take the DOI or a fuzzy title alone.
    if not title:
        opening = set(_letters(page[:800]))
        terms = {t for t in _letters(article["title"]) if len(t) >= 4
                 and t not in {"with", "from", "that", "this", "into", "using", "based"}}
        if abstract and len(opening & surnames) >= 2 and len(opening & terms) >= 3:
            return "abstract-authors"
        raise ValueError("insufficient evidence for a changed or short title")
    byline = set(_letters(page[:1500]))
    if len(surnames & byline) >= 2:
        return "title-authors"
    if (len(names) == 1 and len(rendered.fingerprint(names[0])) >= 8
            and rendered.fingerprint(names[0]) in front[:900]):
        return "title-authors"
    raise ValueError("insufficient independent evidence for journal article")


def url(row: dict) -> str:
    repo, rev = PINS[row["repo"]]
    return f"https://github.com/{repo}/blob/{rev}/{row['file']}"


def installed(con: sqlite3.Connection, row: dict) -> bool:
    data = con.execute("""SELECT d.revision,d.sha256,d.paper,f.path,f.sha256,d.url
        FROM documents d JOIN files f USING(source) JOIN papers p ON d.paper=p.id
        WHERE d.source=? AND f.format='pdf' AND d.kind='paper' AND p.deleted=0 AND d.title=p.title
        AND EXISTS (SELECT 1 FROM passages t WHERE t.source=d.source AND t.path=f.path)""",
        (KEY + row["file"][:-4],))
    return [tuple(e) for e in data] == [(PINS[row["repo"]][1], rendered.edition([row]), row["id"],
                                        row["file"], row["sha256"], url(row))]


def add(con: sqlite3.Connection, root: Path, row: dict, *, fetch: bool = False,
        force: bool = False, check: bool = False) -> bool:
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError("arXiv record is inactive")
    if not force and not check and installed(con, row):
        return False
    pin = PINS[row["repo"]]
    data = pinned_pdf.acquire(root, row, fetch, pin, MAX_BYTES)
    if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != row["blob"]:
        raise ValueError("journal Git blob mismatch")
    page = subprocess.run(["pdftotext", "-f", "1", "-l", "1", "-enc", "UTF-8", "-", "-"],
                          input=data, check=True, timeout=120, capture_output=True).stdout.decode()
    if identity(page, row["doi"], paper) != row["identity"]:
        raise ValueError(f"journal evidence changed for {row['file']}")
    if check:
        if not installed(con, row):
            raise ValueError(f"journal edition absent or changed for {row['file']}")
        return False
    with con:
        index_text(con, iter([(row["file"], "pdf", data)]), source=KEY + row["file"][:-4],
                   title=paper["title"], arxiv=paper["id"], kind="paper", url=url(row),
                   revision=pin[1], license=RIGHTS + " https://doi.org/" + row["doi"])
        if not installed(con, row):
            raise ValueError(f"incomplete journal parse for {row['file']}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "journal")
    parser.add_argument("--only", nargs="+", help="select unversioned arXiv IDs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--force", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = read_manifest()
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error("unknown journal article")
        rows = [r for r in rows if r["id"] in args.only]
    count = 0
    with closing((catalog.readonly if args.check else catalog.connect)(args.db)) as con:
        for i, row in enumerate(rows, 1):
            count += add(con, args.cache, row, fetch=args.fetch, check=args.check, force=args.force)
            if i % 50 == 0:
                print(f"Checked {i}/{len(rows)} journal editions", flush=True)
    print(json.dumps(dict(verified=len(rows), imported=count)))


if __name__ == "__main__":
    main()
