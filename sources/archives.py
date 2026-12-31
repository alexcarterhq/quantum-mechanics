"""Verify and index archived TeX, public PDFs and separately labeled Typst transcriptions."""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import os
import re
import sqlite3
import subprocess
import tempfile
from contextlib import closing
from pathlib import Path, PurePosixPath
from urllib.parse import quote

from literature import catalog, documents
from . import collections, labs, pinned_pdf, reformatted, rendered, stamped

MANIFEST = Path(__file__).with_suffix(".jsonl")
KEY = "archive/"
PINS = {
    "algebra": ("qkwang98/Arxivs", "b6ca03de732f500edc83f580c76599d3df100f87"),
    "physics": ("m-rui001/physics-typst-corpus", "97029c1e0098d287bdd73ccba964bb88a11e8dae"),
    "qml": ("sssshish/Quantum-Papers", "6a1c1512414ea91cf322c8f9a28f99ef152ffcf3"),
    "qaoa": ("shishunyoung/QuantumPapers", "17969da4177639cc97db095fb7e45a1c5b264cdd"),
}
UPSTREAM = dict(path="MANIFEST.csv", file="MANIFEST.csv", bytes=13875,
                blob="687904521b94ded4280a75916f82fdb62d1fadf9",
                sha256="0d2029d59420c7f9812326d5d9042b7601bbe8303f0cf8ccf471a6eecc28aebd")
MAX_PDF = 32 * 1024**2
MAX_TEXT = 2 * 1024**2
FORMATS = {".pdf": "pdf", ".tex": "tex", ".bbl": "bib", ".bib": "bib", ".typ": "txt"}
LABELS = {"tex": "Archived TeX source.", "pdf": "Curated public PDF.",
          "typ": "Derived Typst transcription. Verify formulas against the original."}


def _base(row: dict) -> str:
    if row["repo"] == "algebra":
        return row["id"] + "_source/"
    return "papers/" + row["id"] + ("/src/" if row["format"] == "tex" else "/")


def _check_file(item: dict) -> None:
    if not isinstance(item, dict) or set(item) != {"file", "path", "bytes", "blob", "sha256"}:
        raise ValueError("invalid archive file entry")
    path, size = item["path"], item["bytes"]
    full = PurePosixPath(path)
    if (str(full) != path or full.is_absolute() or ".." in full.parts or not path.isprintable()
            or re.search(r"[\\:#?%]", path) or not re.fullmatch("[0-9a-f]{40}", item["blob"])
            or not re.fullmatch("[0-9a-f]{64}", item["sha256"]) or type(size) is not int
            or not 0 < size <= (MAX_PDF if full.suffix == ".pdf" else MAX_TEXT)):
        raise ValueError("unsafe archive path, size or digest")


def _validate(row: dict) -> None:
    if not isinstance(row, dict) or set(row) != {
            "id", "repo", "format", "identity", "version", "rights", "bytes", "sha256", "files"}:
        raise ValueError("invalid archive entry")
    repo, ident, fmt, files = row["repo"], row["id"], row["format"], row["files"]
    if any(not isinstance(v, str) for k, v in row.items() if k not in {"files", "bytes"}):
        raise ValueError("invalid archive field type")
    if (repo not in PINS or fmt not in LABELS or (repo in {"qml", "qaoa"}) != (fmt == "pdf")
            or fmt == "typ" and repo != "physics" or not re.fullmatch(r"\d{4}\.\d{4,5}", ident)
            or catalog.normalize_id(ident) != (ident, "") or not isinstance(files, list)
            or not 0 < len(files) <= 24):
        raise ValueError("invalid archive repository, identifier or format")
    for item in files:
        _check_file(item)
        name = item["file"]
        if fmt == "pdf":
            if len(files) != 1 or name != ident + ".pdf" or not item["path"].endswith(".pdf"):
                raise ValueError("invalid archive PDF mapping")
        elif (not re.fullmatch(r"[a-zA-Z0-9_./-]+", name) or name.startswith("/")
              or item["path"] != _base(row) + name
              or fmt == "tex" and not name.endswith((".tex", ".bbl", ".bib"))
              or fmt == "typ" and name not in {"main.typ", "refs.bib"}):
            raise ValueError("invalid archive source mapping")
    names = [f["file"] for f in files]
    if (names != sorted(set(names)) or not any(n.endswith("." + fmt) for n in names)
            or type(row["bytes"]) is not int or row["bytes"] != sum(f["bytes"] for f in files)
            or row["bytes"] > (MAX_PDF if fmt == "pdf" else MAX_TEXT)
            or rendered.edition(files) != row["sha256"]):
        raise ValueError("inconsistent archive file list, byte count or edition hash")
    if fmt == "pdf":
        version = row["version"]
        if (row["identity"] not in {"stamp", "title-authors", "title-author", "abstract",
                                    "p2-title-authors-abstract"}
                or bool(version) != (row["identity"] == "stamp")
                or version and not re.fullmatch(r"v[1-9]\d*", version)
                or row["rights"] not in {*labs.LABELS, "arxiv-copy" if version else "source-terms"}):
            raise ValueError("invalid PDF evidence")
    elif row["version"] or row["identity"] not in {"title", "abstract"} or row["rights"] != "source-terms":
        raise ValueError("invalid source evidence")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    rows, seen, hashes = [], set(), set()
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            try:
                _validate(row)
            except (TypeError, AttributeError) as exc:
                raise ValueError("invalid archive field type") from exc
            if row["id"] in seen or row["sha256"] in hashes:
                raise ValueError("duplicate archive paper")
            seen.add(row["id"])
            hashes.add(row["sha256"])
            rows.append(row)
    if not rows:
        raise ValueError("empty archive manifest")
    return rows


def acquire(root: Path, repo: str, item: dict, fetch: bool = False) -> bytes:
    """The cache is flat. Repository paths and TeX input paths are never materialized."""
    _check_file(item)
    target, size = root / item["blob"], item["bytes"]
    if repo not in PINS or root.is_symlink() or target.is_symlink():
        raise ValueError("unsafe archive location")
    missing = not target.exists()
    if missing:
        if not fetch:
            raise FileNotFoundError(f"{target} missing, use --fetch")
        # Interrupted large responses can arrive with a successful HTTP status.
        # Retry short reads only, never accept an oversized or altered file.
        for _ in range(3):
            data = pinned_pdf._download(*PINS[repo], item["path"], size)
            if len(data) >= size:
                break
    else:
        if not target.is_file() or target.stat().st_size != size:
            raise ValueError(f"unexpected cache file {target}")
        with target.open("rb") as handle:
            data = handle.read(size + 1)
    if (len(data) != size or hashlib.sha256(data).hexdigest() != item["sha256"]
            or hashlib.sha1(b"blob %d\0" % size + data).hexdigest() != item["blob"]
            or item["path"].endswith(".pdf") and not data.startswith(b"%PDF-")):
        raise ValueError(f"archive file format, size or digest mismatch for {target}")
    if missing:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            staged = Path(tmp) / "verified"
            staged.write_bytes(data)
            os.link(staged, target)
    return data


def check_inventory(data: bytes, row: dict) -> None:
    """Verify the upstream ID mapping. Its old short hashes predate later text edits.

    acquire() verifies the actual pinned Git blobs and full SHA-256 for all inputs.
    """
    entries = csv.DictReader(io.StringIO(data.decode("utf8")))
    matches = [r for r in entries if r.get("paper") == row["id"]]
    base = "papers/" + row["id"] + "/"
    if (len(matches) != 1 or matches[0].get("arxiv_url") != "https://arxiv.org/abs/" + row["id"]
            or matches[0].get("main_typ") != base + "main.typ"
            or (row["format"] == "tex" and matches[0].get("tex_source_kept") != "yes")
            or (row["format"] == "typ" and matches[0]["main_typ"] != row["files"][0]["path"])):
        raise ValueError(f"upstream archive inventory mismatch for {row['id']}")


def evidence(paper: dict, files: list[tuple[str, str, bytes]]) -> tuple[str, str, str]:
    """Require independent content evidence in addition to the pinned paper locator."""
    if files[0][1] == "pdf":
        def read_page(n: int) -> str:
            command = ["pdftotext", "-f", str(n), "-l", str(n), "-enc", "UTF-8", "-", "-"]
            return subprocess.run(command, input=files[0][2], check=True,
                                  timeout=60, capture_output=True).stdout.decode()

        page = read_page(1)
        if stamped.STAMP.search(page):
            version, reason = collections.evidence(page, paper)
        else:
            try:
                version, reason = labs.identity(page, paper)
            except ValueError:
                try:
                    version, reason = collections.evidence(page, paper)
                except ValueError:
                    # Some platform cover sheets precede the first manuscript page.
                    body = read_page(2)
                    if (labs.identity(body, paper) != ("", "title-authors")
                            or not reformatted.abstract_match(paper.get("abstract", ""),
                                                              reformatted.normalize(body))):
                        raise ValueError("insufficient archive evidence after cover sheet")
                    version, reason = "", "p2-title-authors-abstract"
        return reason, version, labs.terms(page, version)
    title = reformatted.normalize(paper["title"])
    abstract = False
    for name, kind, data in files:
        if kind not in {"tex", "txt"}:
            continue
        _, text = documents.decode(data, kind, name)
        # Some TeX preambles define macros for more than 20,000 characters.
        opening = reformatted.normalize(text[:200000])[:12000]
        if len(title) >= 15 and title in opening:
            return "title", "", "source-terms"
        abstract |= reformatted.abstract_match(paper.get("abstract", ""), opening)
    if abstract:
        return "abstract", "", "source-terms"
    raise ValueError(f"no title or abstract evidence for {paper['id']}")


def file_url(row: dict, path: str) -> str:
    repo, revision = PINS[row["repo"]]
    for entry in row["files"]:
        if entry["file"] == path:
            return f"https://github.com/{repo}/blob/{revision}/{quote(entry['path'])}"
    raise ValueError(f"unlisted archive file {path}")


def url(row: dict) -> str:
    if row["format"] == "pdf":
        return file_url(row, row["files"][0]["file"])
    repo, revision = PINS[row["repo"]]
    return f"https://github.com/{repo}/tree/{revision}/{_base(row).rstrip('/')}"


def rights(row: dict) -> str:
    terms = row["rights"] if row["rights"] in labs.LABELS else (
        "Rights remain with the authors and publishers. Consult this edition for reuse terms.")
    return LABELS[row["format"]] + " " + terms


def _kind(item: dict) -> str:
    return FORMATS[PurePosixPath(item["file"]).suffix]


def installed(con: sqlite3.Connection, row: dict) -> bool:
    source = KEY + row["id"]
    doc = con.execute("""SELECT d.revision,d.sha256,d.paper,d.url,d.license FROM documents d
        JOIN papers p ON d.paper=p.id WHERE d.source=? AND d.kind='paper'
        AND p.deleted=0 AND d.title=p.title
        AND EXISTS (SELECT 1 FROM passages t JOIN files f USING(source,path)
                    WHERE t.source=d.source AND f.format IN ('tex','txt','pdf'))""", (source,)).fetchone()
    if not doc or tuple(doc) != (PINS[row["repo"]][1], row["sha256"], row["id"], url(row), rights(row)):
        return False
    files = con.execute("SELECT path,format,sha256 FROM files WHERE source=? ORDER BY path", (source,))
    return [tuple(f) for f in files] == [(f["file"], _kind(f), f["sha256"]) for f in row["files"]]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    _validate(row)
    if check and (fetch or force):
        raise ValueError("read-only archive check cannot fetch or replace")
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"] or "quant-ph" not in paper["categories"].split():
        raise ValueError(f"inactive or non-quantum archive article {row['id']}")
    files = [(f["file"], _kind(f), acquire(root, row["repo"], f, fetch)) for f in row["files"]]
    if row["repo"] == "physics":
        inventory = acquire(root, "physics", UPSTREAM, fetch)
        check_inventory(inventory, row)
    if evidence(paper, files) != (row["identity"], row["version"], row["rights"]):
        raise ValueError(f"archive identity evidence changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"archive edition absent or changed for {row['id']}")
    with con:
        documents.index_text(con, iter(files), source=KEY + row["id"], title=paper["title"],
                             kind="paper", url=url(row), revision=PINS[row["repo"]][1],
                             license=rights(row), arxiv=row["id"])
        if not installed(con, row):
            raise ValueError(f"incomplete archive parse for {row['id']}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "archives")
    parser.add_argument("--only", nargs="+", help="select unversioned arXiv IDs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fetch", action="store_true", help="download missing pinned files")
    mode.add_argument("--force", action="store_true", help="re-index cached files")
    mode.add_argument("--check", action="store_true", help="verify files and database read-only")
    args = parser.parse_args()
    rows = read_manifest()
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error("unknown archive paper")
        rows = [r for r in rows if r["id"] in args.only]
    with closing((catalog.readonly if args.check else catalog.connect)(args.db)) as con:
        added = sum(add(con, args.cache, row, args.force, fetch=args.fetch, check=args.check)
                    for row in rows)
    print(json.dumps(dict(verified=len(rows), imported=added)))


if __name__ == "__main__":
    main()
