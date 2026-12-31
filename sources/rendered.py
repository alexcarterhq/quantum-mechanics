"""Import a pinned collection of arXiv article renderings. Keep raw content local."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import sqlite3
import subprocess
import unicodedata
from collections import Counter, defaultdict
from contextlib import closing
from pathlib import Path

from literature.catalog import DEFAULT_DB, connect, normalize_id
from literature.documents import MAX_TEXT_BYTES, index_text
from .__main__ import checkout

HERE = Path(__file__).parent
MANIFEST = HERE / "articles.tsv"
ROOT = {
    "repo": "DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph",
    "revision": "db0ac5ee6e521c1f4ef9c3c2109d24bcef095525",
    "root": "papers",
}
FOLDER = f"https://github.com/{ROOT['repo']}/tree/{ROOT['revision']}/{ROOT['root']}"
RIGHTS = "Public research copy. Rights and version-specific terms remain with the source."
KEY = "rendered/"
HEADER = ["file", "version", "identity", "bytes", "sha256"]
SKIP = {"abstract", "proceedings-index", "conversion-failed", "unconfirmed"}
HREF = re.compile(
    r"""(?:href|content)\s*=\s*["'](?:https?://(?:ar5iv\.labs\.)?arxiv\.org)?/(?:html|abs|pdf)/"""
    r"""(\d{4}\.\d{4,5}(?:v\d+)?)(?:/|["'])""", re.I)
STAMP = re.compile(r"arxiv\s*:\s*(\d{4}\.\d{4,5}v\d+)\s*\[", re.I)


def fingerprint(s: str) -> str:
    return "".join(ch for ch in unicodedata.normalize("NFKD", s.casefold()) if ch.isalnum())


def identity(ident: str, suffix: str, data: bytes, title: str) -> tuple[str, str]:
    """Tie a rendering to its ID by the document header or first-page title."""
    if suffix == ".html":
        header = data.partition(b"<article")[0].decode("utf-8")
        header_ids = [normalize_id(v) for v in HREF.findall(header)]
        if header_ids and header_ids[0][0] == ident:
            if b"Conversion to HTML had a Fatal" in data or b"document may be truncated" in data:
                return header_ids[0][1], "conversion-failed"
            if b"ltx_document" in data and b"<article" in data and b"</article>" in data:
                return header_ids[0][1], "html"
            if b"Abstract page for arXiv paper" in data:
                return header_ids[0][1], "abstract"
            if b"eptcs.org" in data and b"EPTCS" in header.encode():
                return header_ids[0][1], "proceedings-index"
            raise ValueError(f"{ident} HTML article missing")
        raise ValueError(f"{ident} HTML header mismatch {header_ids[:3]}")
    if suffix != ".pdf" or not data.startswith(b"%PDF-"):
        raise ValueError(f"not a PDF for {ident}")
    result = subprocess.run(["pdftotext", "-f", "1", "-l", "1", "-enc", "UTF-8", "-", "-"],
                            input=data, capture_output=True, check=True, timeout=90)
    page = result.stdout.decode("utf-8")
    if match := STAMP.search(page):
        base, version = normalize_id(match[1])
        if base == ident:
            return version, "stamp"
        raise ValueError(f"{ident} PDF bears {match[1]}")
    norm = fingerprint(title)
    if len(norm) >= 12 and norm in fingerprint(page[:2500]):
        return "", "title"
    # A bilingual edition may put the English title on a later page.
    whole = subprocess.run(["pdftotext", "-enc", "UTF-8", "-", "-"], input=data,
                           capture_output=True, check=True, timeout=90).stdout.decode("utf-8")
    if len(norm) >= 20 and any(fingerprint(p[:800]).startswith(norm) for p in whole.split("\f")):
        return "", "translated-title"
    return "", "unconfirmed"


def article(conn: sqlite3.Connection, ident: str) -> str:
    row = conn.execute("SELECT title FROM papers WHERE id=? AND deleted=0", (ident,)).fetchone()
    if not row:
        raise ValueError(f"{ident} missing, import the metadata mirror first")
    return row[0]


def inspect_file(path: Path, conn: sqlite3.Connection) -> dict:
    ident, version = normalize_id(path.stem)
    if version or path.is_symlink() or path.stat().st_size > MAX_TEXT_BYTES:
        raise ValueError(f"unexpected rendering {path}")
    data = path.read_bytes()
    ver, basis = identity(ident, path.suffix, data, article(conn, ident))
    return dict(file=path.name, version=ver, identity=basis, bytes=str(len(data)),
                sha256=hashlib.sha256(data).hexdigest())


def read_manifest(path: Path = MANIFEST, *, include_skipped=False) -> dict[str, list[dict]]:
    grouped = defaultdict(list)
    seen = set()
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid article manifest header")
        for entry in reader:
            name = entry["file"]
            if name in seen or not re.fullmatch(r"\d{4}\.\d{4,5}\.(?:html|pdf)", name):
                raise ValueError(f"duplicate or invalid rendering {name}")
            seen.add(name)
            if not re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) or not (
                    0 < int(entry["bytes"]) <= MAX_TEXT_BYTES):
                raise ValueError(f"invalid checksum or size for {name}")
            if entry["version"] and not re.fullmatch(r"v[1-9]\d*", entry["version"]):
                raise ValueError(f"invalid version for {name}")
            basis = ({"html"} | SKIP if name.endswith(".html")
                     else {"stamp", "title", "translated-title", "unconfirmed"})
            if entry["identity"] not in basis:
                raise ValueError(f"invalid identification for {name}")
            if include_skipped or entry["identity"] not in SKIP:
                grouped[Path(name).stem].append(entry)
    if not grouped:
        raise ValueError("empty article manifest")
    return dict(grouped)


def edition(rows: list[dict]) -> str:
    h = hashlib.sha256()
    for row in rows:
        h.update(json.dumps([row["file"], row["sha256"]], ensure_ascii=False).encode() + b"\n")
    return h.hexdigest()


def installed(conn: sqlite3.Connection, ident: str, rows: list[dict]) -> bool:
    key = KEY + ident
    doc = conn.execute("SELECT revision,sha256,paper FROM documents WHERE source=?", (key,)).fetchone()
    if not doc or tuple(doc) != (ROOT["revision"], edition(rows), ident):
        return False
    actual = conn.execute(
        """SELECT f.path,f.sha256 FROM files f WHERE f.source=? AND EXISTS
        (SELECT 1 FROM passages p WHERE p.source=f.source AND p.path=f.path) ORDER BY f.path""", (key,))
    return [tuple(r) for r in actual] == sorted((row["file"], row["sha256"]) for row in rows)


def add(conn: sqlite3.Connection, folder: Path, ident: str, rows: list[dict], force=False) -> bool:
    if not force and installed(conn, ident, rows):
        return False

    def blobs():
        for row in rows:
            path = folder / row["file"]
            if path.is_symlink() or path.stat().st_size != int(row["bytes"]):
                raise ValueError(f"unexpected file {path}")
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != row["sha256"]:
                raise ValueError(f"SHA-256 mismatch for {path}")
            yield path.name, path.suffix[1:], data

    with conn:
        index_text(conn, blobs(), source=KEY + ident, title=article(conn, ident), kind="paper",
                   url=FOLDER, revision=ROOT["revision"], license=RIGHTS, arxiv=ident)
        if not installed(conn, ident, rows):
            raise ValueError(f"incomplete parse for {ident}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=DEFAULT_DB.parent / "reading")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--force", action="store_true", help="reparse completed articles")
    parser.add_argument("--inventory", type=Path, help="write an independent inventory and exit")
    parser.add_argument("--only", nargs="+", help="unversioned identifiers to parse")
    args = parser.parse_args()
    folder = checkout(ROOT, args.cache, args.fetch)
    with closing(connect(args.db)) as conn:
        if args.inventory:
            if args.inventory.resolve() == MANIFEST.resolve():
                parser.error("write a new file and compare with the reviewed inventory")
            entries = [inspect_file(p, conn) for p in sorted(folder.iterdir())]
            with args.inventory.open("x", encoding="utf-8", newline="") as handle:
                writer = csv.DictWriter(handle, fieldnames=HEADER, delimiter="\t", lineterminator="\n")
                writer.writeheader()
                writer.writerows(entries)
            print(dict(Counter(e["identity"] for e in entries)))
            return
        manifest = read_manifest()
        archive = read_manifest(include_skipped=True)
        if {p.name for p in folder.iterdir()} != {e["file"] for rows in archive.values() for e in rows}:
            raise ValueError("unexpected collection inventory")
        keys = list(dict.fromkeys(args.only)) if args.only else list(manifest)
        if set(keys) - manifest.keys():
            parser.error("unknown rendering in --only")
        count = 0
        for n, ident in enumerate(keys, 1):
            count += add(conn, folder, ident, manifest[ident], args.force)
            if n % 25 == 0:
                print(f"Checked {n}/{len(keys)} from {ROOT['repo']}", flush=True)
        print(json.dumps({"checked": len(keys), "imported": count}))


if __name__ == "__main__":
    main()
