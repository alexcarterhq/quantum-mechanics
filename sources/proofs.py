"""Verify article-level TeX retained in a proof archive, independently of its annotations."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import sqlite3
import tempfile
from contextlib import closing
from pathlib import Path

from literature import catalog, documents
from . import pinned_pdf, reformatted, rendered

MANIFEST = Path(__file__).with_suffix(".tsv")
KEY = "proof/"
REPO = "AlexenderSokolov/cross-theory-formal-database"
REVISION = "3b9207c03d9dc146f393f68bcb683bbc4583979a"
BASE = f"https://github.com/{REPO}/blob/{REVISION}/editable-corpus"
FILE = "source0.tex"
LIMITS = {"": 2 * 1024**2, "provenance_": 64 * 1024, "notice_": 32 * 1024}
HEADER = ["id", "version", "code", "identity"] + [
    prefix + key for prefix in LIMITS for key in ("bytes", "blob", "sha256")
]


def folder(row: dict) -> str:
    return "editable-corpus/sources/" + row["code"]


def url(row: dict) -> str:
    return f"{BASE}/sources/{row['code']}/{FILE}"


def rights(row: dict) -> str:
    return ("Concatenated author TeX. Archive records CC BY 4.0, "
            "https://creativecommons.org/licenses/by/4.0/. "
            f"Attribution and source terms: {BASE}/licenses/arxiv-{row['id']}-CC-BY-4.0.txt "
            f"for https://arxiv.org/abs/{row['id']}{row['version']}")


def _validate(row: dict) -> None:
    if (set(row) != set(HEADER) | {"edition"}
            or not re.fullmatch(r"[0-9]{2}(?:0[1-9]|1[0-2])\.[0-9]{5}", row["id"])
            or not re.fullmatch(r"v[1-9][0-9]*", row["version"])
            or not re.fullmatch(r"[1-9][0-9]{3,6}", row["code"])
            or row["identity"] not in {"title-author", "abstract"}):
        raise ValueError("invalid proof archive locator or identity")
    for prefix, maximum in LIMITS.items():
        size = row[prefix + "bytes"]
        if (type(size) is not int or not 0 < size <= maximum
                or not re.fullmatch("[a-f0-9]{40}", row[prefix + "blob"])
                or not re.fullmatch("[a-f0-9]{64}", row[prefix + "sha256"])):
            raise ValueError("invalid proof archive size or digest")
    if rendered.edition([dict(file=FILE, sha256=row["sha256"])]) != row["edition"]:
        raise ValueError("wrong proof edition hash")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    rows, ids, codes, hashes = [], set(), set(), set()
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid proof archive header")
        for row in reader:
            if None in row or not all(row.values()):
                raise ValueError("malformed proof archive record")
            for prefix in LIMITS:
                row[prefix + "bytes"] = int(row[prefix + "bytes"])
            row["edition"] = rendered.edition([dict(file=FILE, sha256=row["sha256"])])
            _validate(row)
            if row["id"] in ids or row["code"] in codes or row["sha256"] in hashes:
                raise ValueError("duplicate proof archive ID, folder or manuscript")
            ids.add(row["id"])
            codes.add(row["code"])
            hashes.add(row["sha256"])
            rows.append(row)
    if not rows:
        raise ValueError("empty proof archive")
    return rows


def _load(root: Path, row: dict, prefix: str, path: str, fetch: bool) -> bytes:
    """One bounded file, in a flat cache keyed by the verified Git blob ID."""
    size, blob = row[prefix + "bytes"], row[prefix + "blob"]
    target = root / blob
    if root.is_symlink() or target.is_symlink():
        raise ValueError("unsafe proof cache location")
    missing = not target.exists()
    if missing:
        if not fetch:
            raise FileNotFoundError(f"{target} missing, use --fetch")
        data = pinned_pdf._download(REPO, REVISION, "editable-corpus/" + path, size)
    else:
        if not target.is_file() or target.stat().st_size != size:
            raise ValueError(f"unexpected cached file {target}")
        with target.open("rb") as handle:
            data = handle.read(size + 1)
    if (len(data) != size or hashlib.sha256(data).hexdigest() != row[prefix + "sha256"]
            or hashlib.sha1(b"blob %d\0" % size + data).hexdigest() != blob):
        raise ValueError(f"proof archive size or digest mismatch for {path}")
    if missing:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            staged = Path(tmp) / "verified"
            staged.write_bytes(data)
            os.link(staged, target)
    return data


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    """Check all three pins, the archive's attribution and its own TeX digest."""
    _validate(row)
    revision = row["id"] + row["version"]
    origin = f"https://arxiv.org/abs/{revision}"
    base = f"sources/{row['code']}/"
    license_path = f"licenses/arxiv-{row['id']}-CC-BY-4.0.txt"
    info = json.loads(_load(root, row, "provenance_", base + "provenance.json", fetch))
    if (not isinstance(info, dict) or info.get("problem_id") != row["code"]
            or info.get("source_id") != "arxiv:" + revision
            or info.get("source_version") != f"arXiv:{revision} (CC BY 4.0)"
            or info.get("source_url") != origin or info.get("license") != "CC BY 4.0"
            or info.get("license_path") != license_path
            or info.get("origin_class") != "human_authored_native_tex"
            or not isinstance(info.get("primary"), dict)
            or info["primary"].get("source_file") != base + FILE
            or info["primary"].get("source_sha256") != row["sha256"]):
        raise ValueError(f"proof provenance mismatch for {revision}")
    notice = _load(root, row, "notice_", license_path, fetch).decode()
    if (not re.search(re.escape(origin) + r"(?![a-zA-Z0-9])", notice)
            or "CC BY 4.0" not in notice
            or "creativecommons.org/licenses/by/4.0/" not in notice):
        raise ValueError(f"invalid proof rights notice for {revision}")
    return _load(root, row, "", base + FILE, fetch)


def identity(tex: bytes, paper: dict) -> str:
    """Require independent title and author evidence or a long abstract match."""
    _, text = documents.decode(tex, "tex", FILE)
    before, _, body = text.partition(r"\begin{document}")
    if ("\0" in text or r"\documentclass" not in before or r"\end{document}" not in body):
        raise ValueError("expected a complete TeX document")
    start = before[-14000:] + "\n" + body[:16000]
    # Match two math spellings literally, without evaluating arbitrary macros.
    start = re.sub(r"\\delta(?![A-Za-z])", "δ", start)
    if r"\newcommand{\ZZ}{\mathbb{Z}}" in before:
        start = re.sub(r"\\ZZ(?![A-Za-z])", "Z", start)
    opening = reformatted.normalize(start)
    title = reformatted.normalize(re.sub(r"\\delta(?![A-Za-z])", "δ", paper["title"]))
    if len(title) >= 15 and title in opening:
        names = paper.get("authors", [])
        if isinstance(names, str):
            names = names.split(",")
        for name in names:
            words = name.split()
            if len(words) >= 2:
                initials = "".join(w[0] for w in words[:-1]) + words[-1]
                if any(len(s) >= 7 and s in opening for s in
                       (reformatted.normalize(name), reformatted.normalize(initials))):
                    return "title-author"
    if reformatted.abstract_match(paper.get("abstract", ""), opening):
        return "abstract"
    raise ValueError(f"no title-author or abstract evidence for {paper['id']}")


def installed(con: sqlite3.Connection, row: dict) -> bool:
    source = KEY + row["id"]
    doc = con.execute("""SELECT d.paper,d.revision,d.sha256,d.url,d.license
        FROM documents d JOIN papers p ON p.id=d.paper
        WHERE d.source=? AND d.kind='paper' AND p.deleted=0 AND d.title=p.title
        AND EXISTS (SELECT 1 FROM passages t WHERE t.source=d.source AND t.path=?)""",
        (source, FILE)).fetchone()
    if not doc or tuple(doc) != (row["id"], REVISION, row["edition"], url(row), rights(row)):
        return False
    parts = con.execute("SELECT path,format,sha256 FROM files WHERE source=?", (source,))
    return [tuple(f) for f in parts] == [(FILE, "tex", row["sha256"])]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    if check and (fetch or force):
        raise ValueError("read-only proof check cannot fetch or replace")
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError(f"deleted article {row['id']}")
    data = acquire(root, row, fetch)
    if identity(data, paper) != row["identity"]:
        raise ValueError(f"proof identity changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"proof edition missing or mismatched for {row['id']}")
    with con:
        documents.index_text(con, iter([(FILE, "tex", data)]), source=KEY + row["id"],
                             title=paper["title"], kind="paper", url=url(row), revision=REVISION,
                             license=rights(row), arxiv=row["id"])
        if not installed(con, row):
            raise ValueError(f"incomplete proof archive parse for {row['id']}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "proofs")
    parser.add_argument("--only", nargs="+", help="restrict to unversioned arXiv IDs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fetch", action="store_true", help="retrieve missing pinned files")
    mode.add_argument("--stage", action="store_true",
                      help="download and verify the cache only, without opening a database")
    mode.add_argument("--check", action="store_true", help="verify cache and index read-only")
    mode.add_argument("--force", action="store_true", help="reparse the cached editions")
    args = parser.parse_args()
    rows = read_manifest()
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error("unknown proof archive ID")
        rows = [r for r in rows if r["id"] in args.only]
    if args.stage:
        for row in rows:
            acquire(args.cache, row, fetch=True)
        print(json.dumps(dict(staged=len(rows), imported=0)))
        return
    with closing((catalog.readonly if args.check else catalog.connect)(args.db)) as con:
        added = sum(add(con, args.cache, row, args.force, fetch=args.fetch, check=args.check)
                    for row in rows)
    print(json.dumps(dict(verified=len(rows), imported=added)))


if __name__ == "__main__":
    main()
