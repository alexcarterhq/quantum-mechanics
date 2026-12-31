"""Check independently identified PDF editions from the reformatted collection.

Use the source file's own first page and the indexed metadata to establish
identity. Never transfer evidence about a PDF to the TeX in the same folder.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import sqlite3
import subprocess
from collections import Counter
from contextlib import closing
from pathlib import Path

from . import reformatted as tex
from .__main__ import checkout
from .rendered import article, edition, fingerprint
from literature.catalog import DEFAULT_DB, connect, get_article, normalize_id, readonly
from literature.documents import MAX_TEXT_BYTES, index_text

MANIFEST = Path(__file__).with_name("pdf.tsv")
KEY = "paper-pdf/"
HEADER = ["folder", "id", "version", "identity", "bytes", "sha256"]
ACCEPTED = {"stamp", "legacy-id", "title", "abstract", "title-author"}
STAMP = re.compile(
    r"arxiv\s*:\s*((?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7})v[1-9]\d*)\s*"
    r"(?:\[[^\[\]\n]{1,40}\]\s*)?\d{1,2}\s*[a-z]{3}\s*(?:19|20)\d{2}\b", re.I)
LEGACY = re.compile(r"(?mi)^[ \t]*([a-z.-]+/\d{7})[ \t]*$")


def evidence(ident: str, text: str, title: str, metadata: dict | None = None) -> tuple[str, str]:
    """Prefer explicit, dated version stamps, including archive-specific IDs."""
    matches = [normalize_id(x) for x in STAMP.findall(text)]
    if matches:
        if len(set(matches)) != 1 or matches[0][0] != ident:
            return "", "conflict"
        return matches[0][1], "stamp"
    if "/" in ident and ident in LEGACY.findall(text[:600]):
        return "", "legacy-id"
    norm = fingerprint(title)
    if len(norm) >= 12 and norm in fingerprint(text[:2500]):
        return "", "title"
    # "Weeks 1 to 50" and "(1–50)" identify the same installment. Preserve
    # both numbers and handle Greek symbols written out in the metadata.
    opening = re.sub(r"\bWeeks\s+(\d+)\s+to\s+(\d+)\b", r"\1-\2", text[:2500])
    key, page = tex.normalize(title), tex.normalize(opening)
    if len(key) >= 20 and key in page:
        return "", "title"
    if metadata:
        if tex.abstract_match(metadata.get("abstract", ""), page):
            return "", "abstract"
        # A lecture manuscript can omit "Lecture" on its title page.
        authors = metadata.get("authors", [])
        if (key.startswith("lecturenoteson") and len(key) >= 30 and
                isinstance(authors, list) and len(authors) == 1 and
                len(tex.normalize(authors[0])) >= 8 and
                page.startswith(key.removeprefix("lecture") + tex.normalize(authors[0]))):
            return "", "title-author"
    return "", "unconfirmed"


def inspect(root: Path, folder: str, con: sqlite3.Connection) -> dict:
    ident = tex.id_from_dir(folder)
    if not ident:
        raise ValueError("unknown folder")
    path = root / folder / (folder + ".pdf")
    if path.is_symlink() or path.parent.is_symlink() or path.stat().st_size > MAX_TEXT_BYTES:
        raise ValueError(f"unexpected PDF path or size {path}")
    data = path.read_bytes()
    version, basis = "", "unreadable"
    if data.startswith(b"%PDF-"):
        result = subprocess.run(
            ["pdftotext", "-f", "1", "-l", "1", "-enc", "UTF-8", "-", "-"],
            input=data, capture_output=True, timeout=60)
        page = result.stdout.decode("utf-8")
        if result.returncode == 0 and page.strip():
            title = article(con, ident)
            version, basis = evidence(ident, page, title)
            if basis == "unconfirmed":
                version, basis = evidence(ident, page, title, get_article(con, ident))
    return dict(folder=folder, id=ident, version=version, identity=basis, bytes=str(len(data)),
                sha256=hashlib.sha256(data).hexdigest())


def paths(root: Path) -> list[str]:
    inventory = subprocess.check_output(
        ["git", "-C", str(root), "ls-tree", "-r", "--name-only", tex.ROOT["revision"]],
        text=True).splitlines()
    names = {r["folder"] for r in tex.read_manifest(include_unverified=True)}
    return sorted(k for path in inventory if (k := path.partition("/")[0]) in names
                  and path == f"{k}/{k}.pdf")


def acquire(root: Path, folders: list[str], fetch: bool) -> None:
    missing = [f"/{k}/{k}.pdf" for k in folders if not (root / k / (k + ".pdf")).is_file()]
    if not missing:
        return
    if not fetch:
        raise FileNotFoundError(f"missing {len(missing)} PDF files, use --fetch")
    # Only widen a sparse checkout of the pinned repository. Preserve TeX files
    # and existing sparse patterns, and avoid downloading all the figure PDFs.
    if subprocess.check_output(["git", "-C", str(root), "config", "--get", "core.sparseCheckout"],
                               text=True).strip() != "true":
        raise ValueError("missing PDFs in a non-sparse checkout")
    subprocess.run(["git", "-C", str(root), "sparse-checkout", "add", "--stdin"],
                   input="\n".join(missing) + "\n", text=True, check=True)


def read_manifest(path: Path = MANIFEST, *, include_skipped: bool = False) -> list[dict]:
    rows, seen, digests = [], set(), {}
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid PDF inventory header")
        for row in reader:
            k = row["folder"]
            if k in seen or tex.id_from_dir(k) != row["id"]:
                raise ValueError(f"duplicate folder or wrong PDF identifier {k}")
            seen.add(k)
            if ((row["identity"] == "stamp") != bool(row["version"]) or
                    row["version"] and not re.fullmatch(r"v[1-9]\d*", row["version"])):
                raise ValueError(f"unexpected version tag in {k}")
            if not re.fullmatch("[a-f0-9]{64}", row["sha256"]) or not (
                    0 < int(row["bytes"]) <= MAX_TEXT_BYTES):
                raise ValueError(f"invalid PDF digest or size for {k}")
            if row["identity"] not in ACCEPTED | {"unconfirmed", "conflict", "unreadable"}:
                raise ValueError(f"unknown identity basis {k}")
            duplicate = row["sha256"] in digests
            identity = row["id"], row["version"], row["identity"], row["bytes"]
            if digests.setdefault(row["sha256"], identity) != identity:
                raise ValueError(f"conflicting identities for identical PDF bytes in {k}")
            if include_skipped or (row["identity"] in ACCEPTED and not duplicate):
                rows.append(row)
    if not rows:
        raise ValueError("empty PDF inventory")
    return rows


def installed(con: sqlite3.Connection, row: dict) -> bool:
    name = row["folder"] + ".pdf"
    expected = edition([dict(file=name, sha256=row["sha256"])])
    doc = con.execute("""SELECT revision,d.sha256,paper,f.path,f.sha256
        FROM documents d JOIN files f USING(source)
        WHERE source=? AND EXISTS (SELECT 1 FROM passages p WHERE p.source=d.source)""",
        (KEY + row["folder"],)).fetchall()
    return [tuple(r) for r in doc] == [
        (tex.ROOT["revision"], expected, row["id"], name, row["sha256"])]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False) -> bool:
    if row["identity"] not in ACCEPTED:
        raise ValueError("missing PDF identity evidence")
    if not force and installed(con, row):
        return False
    k = row["folder"]
    path = root / k / (k + ".pdf")
    if path.parent.is_symlink() or path.is_symlink() or path.stat().st_size != int(row["bytes"]):
        raise ValueError(f"unexpected file {path}")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError(f"digest mismatch for {k}")
    with con:
        index_text(con, iter([(path.name, "pdf", data)]), source=KEY + k,
                   title=article(con, row["id"]), arxiv=row["id"], kind="paper",
                   url=f"{tex.URL}/{k}", revision=tex.ROOT["revision"],
                   license="Public research copy. Rights remain with the source. No republication.")
        if not installed(con, row):
            raise ValueError(f"incomplete PDF parse for {k}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=DEFAULT_DB.parent / "reading")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--inventory", type=Path, help="inspect first pages and exit")
    parser.add_argument("--only", nargs="+", help="restrict to the specified unversioned IDs")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    root = checkout(tex.ROOT, args.cache, args.fetch)
    candidates = paths(root)
    if args.inventory:
        acquire(root, candidates, args.fetch)
        counts = Counter()
        with closing(readonly(args.db)) as db, args.inventory.open(
                "x", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=HEADER, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            for i, k in enumerate(candidates, 1):
                row = inspect(root, k, db)
                counts[row["identity"]] += 1
                writer.writerow(row)
                if i % 50 == 0:
                    stream.flush()
                    print(i, counts, flush=True)
        print(json.dumps(counts))
        return
    if candidates != sorted(e["folder"] for e in read_manifest(include_skipped=True)):
        raise ValueError("unexpected PDF inventory")
    entries = read_manifest()
    if args.only:
        if set(args.only) - {e["id"] for e in entries}:
            parser.error("unknown or unconfirmed PDF")
        entries = [e for e in entries if e["id"] in args.only]
    acquire(root, [e["folder"] for e in entries], args.fetch)
    added = 0
    with closing(connect(args.db)) as db:
        for i, row in enumerate(entries, 1):
            added += add(db, root, row, args.force)
            if i % 50 == 0:
                print(f"Checked {i}/{len(entries)} PDF editions", flush=True)
    print(json.dumps(dict(verified=len(entries), imported=added)))


if __name__ == "__main__":
    main()
