"""Verify lab-hosted quantum papers and a separate curated public PDF collection."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import sqlite3
import subprocess
import tempfile
import unicodedata
from contextlib import closing
from pathlib import Path, PurePosixPath
from urllib.parse import quote

from literature import catalog, documents
from . import collections, journal, pinned_pdf, reformatted, rendered, stamped

MANIFEST = Path(__file__).with_suffix(".tsv")
HEADER = ["repo", "path", "file", "id", "identity", "doi", "version", "bytes", "blob", "sha256",
          "provenance", "rights"]
KEY = "lab/"
PINS = {
    "kwiat": ("KwiatLab/group-website-jekyll", "c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2"),
    "anantram": ("anantrammp/anantrammp.github.io", "f3b75d31ce53382cf41c41667705e263874a7858"),
    "bose": ("Bose-Research-Group/bose-research-group.github.io", "3508edc00c4b48aac5d3648d8bf32681925b4e1e"),
    "princeton": ("QuantumArchitecturePrinceton/QuantumArchitecturePrinceton.github.io",
                  "2e0d646cb70f3807bf5236be6ae57bb84f9d5304"),
    "gates": ("algotradingfervid/quantum-characterization-literature",
              "ca3f7a503bc3037ace156c1ab0c9c2e97b48beaf"),
}
PREFIX = {"kwiat": "papers/My Collection.Data/PDF/", "anantram": "files/publications/",
          "bose": "content/publication/", "princeton": "publications/",
          "gates": "01_gate_calibration/"}
LABELS = {
    "CC-BY-3.0": ("Creative Commons Attribution 3.0 License",),
    "CC-BY-4.0": ("Creative Commons Attribution License 4.0",
                  "Creative Commons Attribution 4.0 International License"),
    "CC-BY-NC-4.0": ("Creative Commons Attribution NonCommercial License 4.0",),
}
MAX_BYTES = 12 * 1024**2
DOI = re.compile(r"(?<!\w)10[.]\d{4,9}/[a-z0-9._()/;:-]+", re.I)


def is_lab(row: dict) -> bool:
    return row["repo"] in {"kwiat", "bose", "anantram", "princeton"}


def terms(page: str, version: str) -> str:
    text = " ".join(page.split())
    for label, notices in LABELS.items():
        if any(notice in text for notice in notices):
            return label
    return "arxiv-copy" if version else "source-terms"


def valid_path(row: dict) -> bool:
    path = PurePosixPath(row["path"])
    return (row["repo"] in PINS and row["path"].startswith(PREFIX[row["repo"]])
            and str(path) == row["path"] and not path.is_absolute()
            and ".." not in path.parts and path.suffix == ".pdf" and row["path"].isprintable()
            and not re.search(r"[\\:#?%]", row["path"])
            and row["file"] == row["id"].replace("/", "-") + ".pdf"
            and re.fullmatch(r"[a-zA-Z0-9.-]+[.]pdf", row["file"]) is not None)


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    rows, ids, hashes, paths = [], set(), set(), set()
    with path.open(encoding="utf8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid lab manifest header")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError("malformed lab manifest row")
            key = row["repo"], row["path"]
            ident, version = row["id"], row["version"]
            if (not valid_path(row) or catalog.normalize_id(ident) != (ident, "")
                    or ident in ids or key in paths or row["sha256"] in hashes
                    or row["provenance"] != ("lab" if is_lab(row) else "curated")
                    or row["rights"] not in {*LABELS, "arxiv-copy" if version else "source-terms"}
                    or row["identity"] not in {"title-authors", "stamp"}
                    or bool(version) != (row["identity"] == "stamp")
                    or version and not re.fullmatch(r"v[1-9]\d*", version)
                    or row["doi"] and not DOI.fullmatch(row["doi"])
                    or not 0 < int(row["bytes"]) <= MAX_BYTES
                    or not re.fullmatch(r"[0-9a-f]{40}", row["blob"])
                    or not re.fullmatch(r"[0-9a-f]{64}", row["sha256"])):
                raise ValueError(f"invalid or duplicate lab edition {ident}")
            rows.append(row)
            ids.add(ident)
            paths.add(key)
            hashes.add(row["sha256"])
    if not rows:
        raise ValueError("empty lab inventory")
    return rows


def identity(page: str, paper: dict, doi: str = "") -> tuple[str, str]:
    """Compare the actual first page with the metadata, independent of filenames."""
    if doi and doi.casefold() not in {v.rstrip(".,;").casefold() for v in DOI.findall(page)}:
        raise ValueError("lab DOI absent from first page")
    title = rendered.fingerprint(paper["title"])
    head = unicodedata.normalize("NFKD", page[:2500].casefold())
    offsets = [i for i, c in enumerate(head) if c.isalnum()]
    start = "".join(head[i] for i in offsets).find(title)
    stamp = stamped.STAMP.search(page)
    if len(title) < (16 if stamp else 18) or not 0 <= start < 450:
        raise ValueError("no complete title match on the lab copy")
    if stamp:
        return collections.evidence(page, paper)  # Reject conflicting or malformed dated stamps.
    after = offsets[start + len(title) - 1] + 1
    byline = head[after:after + 350]
    names = paper.get("authors", [])
    if isinstance(names, str):
        names = names.split(",")
    surnames = {words[-1] for name in names
                if (words := journal._letters(name)) and len(words[-1]) >= 3}
    if len(set(journal._letters(byline)) & surnames) >= 2:
        return "", "title-authors"
    if len(names) == 1 and len(name := rendered.fingerprint(names[0])) >= 8:
        if name in rendered.fingerprint(byline):
            return "", "title-authors"
    raise ValueError("no corroborating authors on the lab copy")


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    target = root / row["file"]
    size = int(row["bytes"])
    if (not valid_path(row) or not 0 < size <= MAX_BYTES
            or target.is_symlink() or root.is_symlink()):
        raise ValueError("unsafe lab path or PDF size")
    missing = not target.exists()
    if missing:
        if not fetch:
            raise FileNotFoundError(f"{target} missing, use --fetch")
        data = pinned_pdf._download(*PINS[row["repo"]], row["path"], size)
    else:
        if not target.is_file() or target.stat().st_size != size:
            raise ValueError(f"unexpected cached lab PDF at {target}")
        with target.open("rb") as f:
            data = f.read(size + 1)
    if (len(data) != size or not data.startswith(b"%PDF-")
            or hashlib.sha256(data).hexdigest() != row["sha256"]
            or hashlib.sha1(b"blob %d\0" % size + data).hexdigest() != row["blob"]):
        raise ValueError(f"lab PDF format, size or digest mismatch for {target}")
    if missing:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as temp:
            staged = Path(temp) / "verified.pdf"
            staged.write_bytes(data)
            os.link(staged, target)
    return data


def url(row: dict) -> str:
    repo, rev = PINS[row["repo"]]
    return f"https://github.com/{repo}/blob/{rev}/{quote(row['path'])}"


def rights(row: dict) -> str:
    access = "Author-hosted research copy." if is_lab(row) else "Curated public PDF."
    label = row["rights"]
    if label not in LABELS:
        label = "Rights remain with the authors and publishers. Consult this edition for reuse terms."
    return f"{access} {label}" + (" https://doi.org/" + row["doi"] if row["doi"] else "")


def installed(con: sqlite3.Connection, row: dict) -> bool:
    result = con.execute("""SELECT d.revision,d.sha256,d.paper,f.path,f.sha256,d.url,d.license
        FROM documents d JOIN files f USING(source) JOIN papers p ON d.paper=p.id
        WHERE d.source=? AND f.format='pdf' AND d.kind='paper' AND p.deleted=0 AND d.title=p.title
        AND EXISTS (SELECT 1 FROM passages t WHERE t.source=d.source AND t.path=f.path)""",
        (KEY + row["id"],))
    return [tuple(r) for r in result] == [(PINS[row["repo"]][1], rendered.edition([row]), row["id"],
                                          row["file"], row["sha256"], url(row), rights(row))]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError("lab paper metadata is inactive")
    data = acquire(root, row, fetch)
    page = subprocess.run(["pdftotext", "-f", "1", "-l", "1", "-enc", "UTF-8", "-", "-"],
                          input=data, check=True, timeout=60, capture_output=True).stdout.decode()
    if identity(page, paper, row["doi"]) != (row["version"], row["identity"]):
        raise ValueError(f"lab evidence changed for {row['id']}")
    if not is_lab(row) and not row["version"] and not reformatted.abstract_match(
            paper.get("abstract", ""), reformatted.normalize(page[:4500])):
        raise ValueError(f"missing curated abstract evidence for {row['id']}")
    if terms(page, row["version"]) != row["rights"]:
        raise ValueError(f"first-page rights notice changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"lab edition absent or changed for {row['id']}")
    with con:
        documents.index_text(con, iter([(row["file"], "pdf", data)]), source=KEY + row["id"],
                             title=paper["title"], kind="paper", url=url(row), license=rights(row),
                             arxiv=row["id"], revision=PINS[row["repo"]][1])
        if not installed(con, row):
            raise ValueError(f"incomplete lab parse for {row['id']}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "labs")
    parser.add_argument("--only", nargs="+", help="select unversioned arXiv IDs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fetch", action="store_true", help="download missing pinned PDFs")
    mode.add_argument("--force", action="store_true", help="re-index cached PDFs")
    mode.add_argument("--check", action="store_true", help="check files and installation read-only")
    args = parser.parse_args()
    rows = read_manifest()
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error("unknown lab paper")
        rows = [r for r in rows if r["id"] in args.only]
    with closing((catalog.readonly if args.check else catalog.connect)(args.db)) as con:
        added = sum(add(con, args.cache, row, args.force, fetch=args.fetch, check=args.check)
                    for row in rows)
    print(json.dumps(dict(verified=len(rows), imported=added)))


if __name__ == "__main__":
    main()
