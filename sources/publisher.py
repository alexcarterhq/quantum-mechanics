"""Replay the CC BY 4.0 quant-ph sources in Quantum's publisher test fixtures."""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import re
import sqlite3
import tarfile
import tempfile
from contextlib import closing
from pathlib import Path

from literature import bulk, catalog, documents
from . import pinned_pdf, rendered
from .reformatted import normalize

MANIFEST = Path(__file__).with_suffix(".tsv")
HEADER = ["id", "version", "file", "bytes", "sha256", "files", "edition"]
KEY = "publisher/"
REPO = "quantum-journal/o3po"
REVISION = "6796426903430536fa8f78709b397fd85459c47f"
FOLDER = "tests/resources/arxiv"
URL = f"https://github.com/{REPO}/blob/{REVISION}/{FOLDER}"
LICENSE = dict(file="license.txt", bytes=269,
               sha256="90a2b5fcd470f58d3cd5bedbe825bd2ec873e54d555f6144a39956241c2cde58")
RIGHTS = ("CC BY 4.0 https://creativecommons.org/licenses/by/4.0/ "
          f"Copyright remains with the original holders. {URL}/license.txt")
NAME = re.compile(r"(\d{4}\.\d{4,5})(v[1-9]\d*)?\.(tex|tar\.gz)")
MAX_BYTES = 3 * 1024**2
MAX_EXPANDED = 16 * 1024**2
MAX_MEMBERS = 128
# An invalid mixed-encoding generated bibliography with the original .bib
# present, class documentation, and a second draft with a different title.
OMIT = {("2006.01273", "main.bbl"), ("2006.12475", "quantumarticle.tex"),
        ("2107.12944", "multiparameter.tex")}
ENCODINGS = {"1801.03508": {"LME_revision.tex": "latin1"}}


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    rows, ids, hashes = [], set(), set()
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid publisher manifest header")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError("malformed publisher row")
            match = NAME.fullmatch(row["file"])
            row["bytes"], row["files"] = int(row["bytes"]), int(row["files"])
            if (not match or (match[1], match[2] or "") != (row["id"], row["version"])
                    or row["id"] in ids or row["sha256"] in hashes
                    or not 0 < row["bytes"] <= MAX_BYTES or not 0 < row["files"] <= MAX_MEMBERS
                    or not all(re.fullmatch("[0-9a-f]{64}", row[k]) for k in ("sha256", "edition"))):
                raise ValueError(f"duplicate or invalid publisher record {row['file']}")
            ids.add(row["id"])
            hashes.add(row["sha256"])
            rows.append(row)
    if not rows:
        raise ValueError("empty publisher manifest")
    return rows


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    name, size = row["file"], row["bytes"]
    path = root / name
    if ((row != LICENSE and not NAME.fullmatch(name)) or not 0 < size <= MAX_BYTES
            or root.is_symlink() or path.is_symlink()):
        raise ValueError("unsafe publisher cache path or size")
    missing = not path.exists()
    if missing:
        if not fetch:
            raise FileNotFoundError(f"{path} missing, use --fetch")
        data = pinned_pdf._download(REPO, REVISION, f"{FOLDER}/{name}", size)
    else:
        if not path.is_file() or path.stat().st_size != size:
            raise ValueError(f"unexpected cached publisher file {name}")
        with path.open("rb") as stream:
            data = stream.read(size + 1)
    if len(data) != size or hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError(f"publisher size or digest mismatch for {name}")
    if missing:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as temp:
            staged = Path(temp) / "verified"
            staged.write_bytes(data)
            os.link(staged, path)
    return data


def unpack(name: str, data: bytes) -> list[tuple[str, str, bytes]]:
    """Handle the actual plain TeX and gzip-tar formats. Never extract to disk."""
    match = NAME.fullmatch(name)
    if not match or not 0 < len(data) <= MAX_BYTES:
        raise ValueError("invalid publisher payload")
    if match[3] == "tex":
        if b"\0" in data or not re.search(rb"\\documentclass\b", data):
            raise ValueError("expected plain TeX source")
        return [(name, "tex", data)]
    with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
        decoded = stream.read(MAX_EXPANDED + 1)
    if len(decoded) > MAX_EXPANDED:
        raise ValueError("publisher decompressed size exceeds limit")
    seen, files = set(), []
    remaining = MAX_EXPANDED
    with tarfile.open(fileobj=io.BytesIO(decoded), mode="r:") as archive:
        for n, member in enumerate(archive, 1):
            path = bulk.safe_name(member)
            if n > MAX_MEMBERS or path in seen:
                raise ValueError("duplicate path or too many publisher members")
            seen.add(path)
            if member.isdir() or (match[1], str(path)) in OMIT:
                continue
            kind = {".tex": "tex", ".bib": "bib", ".bbl": "bib"}.get(path.suffix)
            if (match[1], str(path)) == ("2202.11338", "main.txt"):
                kind = "tex"  # The publisher uses this name for the LaTeX document.
            if kind is None:
                continue
            raw = bulk.read_member(archive, member, remaining)
            if b"\0" in raw:
                raise ValueError("binary publisher source")
            remaining -= len(raw)
            files.append((str(path), kind, raw))
    if not any(k == "tex" for _, k, _ in files):
        raise ValueError("no publisher TeX file")
    return sorted(files)


def identity(files: list[tuple[str, str, bytes]], paper: dict) -> str:
    """Require the entire title and a full author name in one manuscript opening."""
    names = paper.get("authors", [])
    if isinstance(names, str):
        names = names.split(",")
    authors = [normalize(n) for n in names if len(n.split()) >= 2]
    title = normalize(paper["title"])
    for path, kind, raw in files:
        if kind != "tex" or not re.search(rb"\\documentclass\b", raw):
            continue
        encoding = ENCODINGS.get(paper["id"], {}).get(path)
        text = raw.decode(encoding) if encoding else documents.decode(raw, kind, path)[1]
        head = normalize(text[:40000])[:4000]
        if (len(title) >= 18 and title in head
                and any(len(a) >= 8 and a in head for a in authors)):
            return path
    raise ValueError(f"no title and author match for {paper['id']}")


def installed(con: sqlite3.Connection, row: dict) -> bool:
    source = KEY + row["id"]
    doc = con.execute("""SELECT d.paper,d.revision,d.url,d.license,d.sha256
        FROM documents d JOIN papers p ON d.paper=p.id
        WHERE d.source=? AND d.kind='paper' AND d.title=p.title AND p.deleted=0""",
        (source,)).fetchone()
    if not doc or tuple(doc) != (row["id"], REVISION, f"{URL}/{row['file']}", RIGHTS, row["edition"]):
        return False
    files = [dict(r) for r in con.execute("""SELECT f.path AS file,f.sha256
        FROM files f WHERE f.source=? AND EXISTS
        (SELECT 1 FROM passages p WHERE p.source=f.source AND p.path=f.path) ORDER BY f.path""",
        (source,))]
    return len(files) == row["files"] and rendered.edition(files) == row["edition"]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    ident = row["id"]
    paper = catalog.get_article(con, ident)
    if paper["deleted"] or "quant-ph" not in paper["categories"].split():
        raise ValueError(f"not an active quant-ph record: {ident}")
    acquire(root, LICENSE, fetch)
    files = unpack(row["file"], acquire(root, row, fetch))
    identity(files, paper)
    digest = rendered.edition([dict(file=name, sha256=hashlib.sha256(data).hexdigest())
                               for name, _, data in files])
    if len(files) != row["files"] or digest != row["edition"]:
        raise ValueError(f"publisher edition mismatch for {ident}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"missing or mismatched publisher installation for {ident}")
    with con:
        documents.index_text(con, iter(files), source=KEY + ident, title=paper["title"], kind="paper",
                             url=f"{URL}/{row['file']}", revision=REVISION, license=RIGHTS,
                             arxiv=ident, encodings=ENCODINGS.get(ident))
        if not installed(con, row):
            raise ValueError(f"incomplete publisher parse for {ident}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "publisher")
    parser.add_argument("--only", nargs="+", help="restrict to unversioned arXiv IDs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fetch", action="store_true", help="fetch missing pinned files")
    mode.add_argument("--check", action="store_true", help="check cached sources and index read-only")
    mode.add_argument("--force", action="store_true", help="re-index cached sources")
    args = parser.parse_args()
    rows = read_manifest()
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error("unknown publisher ID")
        rows = [r for r in rows if r["id"] in args.only]
    opened = catalog.readonly if args.check else catalog.connect
    with closing(opened(args.db)) as con:
        added = sum(add(con, args.cache, row, args.force, fetch=args.fetch, check=args.check)
                    for row in rows)
    print(json.dumps(dict(verified=len(rows), imported=added)))


if __name__ == "__main__":
    main()
