"""Read pinned many-body article renderings independently of the benchmark results."""
from __future__ import annotations

import argparse
import csv
import hashlib
import html
import json
import os
import re
import sqlite3
import tempfile
from contextlib import closing
from datetime import date
from pathlib import Path

from literature import catalog, documents, latexml
from . import pinned_pdf, reformatted, rendered, stamped

KEY = "manybody/"
MANIFEST = Path(__file__).with_suffix(".tsv")
REPO = "quantum-many-body-leaderboard/quantum-many-body-leaderboard"
REVISION = "f98923b811e2e8b76bb8ffd1bcebd13217828984"
BASE = f"https://github.com/{REPO}/blob/{REVISION}/sources"
MAX_BYTES = 7 * 1024**2
HEADER = ["id", "file", "version", "identity", "license", "glyphs", "bytes", "blob", "sha256"]
MONTHS = "jan feb mar apr may jun jul aug sep oct nov dec".split()
IDENT = re.compile(r"(?:cond-mat/[0-9]{2}(?:0[1-9]|1[0-2])[0-9]{3}|"
                   r"[0-9]{2}(?:0[1-9]|1[0-2])\.[0-9]{4,5})")
LICENSE = re.compile(r"""<a\b[^>]*\bid=["']license-tr["'][^>]*>\s*License:\s*([^<]*)</a>""",
                     re.I)


def url(row: dict) -> str:
    return f"{BASE}/{row['file']}"


def rights(row: dict) -> str:
    fmt = "LaTeXML rendering" if row["file"].endswith(".html") else "PDF text extraction"
    notice = f"HTML license label: {row['license']}. " if row["license"] else ""
    loss = f"Lossy extraction, {row['glyphs']} control glyphs replaced by U+FFFD. " if row["glyphs"] else ""
    return (f"{fmt} held by the Quantum Many-Body Leaderboard. {notice}{loss}"
            "Research copy only. Article rights are separate from the repository license. "
            f"Check https://arxiv.org/abs/{row['id']}{row['version']} before reuse.")


def _validate(row: dict) -> None:
    suffix = Path(row["file"]).suffix
    if (set(row) != set(HEADER) | {"edition"} or not IDENT.fullmatch(row["id"])
            or suffix not in {".html", ".txt"}
            or row["file"] != row["id"].replace("/", "-") + suffix
            or row["identity"] not in {"title-author", "abstract", "title-header"}
            or (row["version"] and not re.fullmatch("v[1-9][0-9]*", row["version"]))
            or (suffix == ".html" and (not row["version"] or row["glyphs"]))
            or (suffix == ".txt" and (row["license"] or row["identity"] == "title-header"))
            or not re.fullmatch("[a-zA-Z0-9 .:/()-]{0,128}", row["license"])
            or type(row["bytes"]) is not int or not 0 < row["bytes"] <= MAX_BYTES
            or type(row["glyphs"]) is not int or not 0 <= row["glyphs"] <= row["bytes"] // 100
            or not re.fullmatch("[0-9a-f]{40}", row["blob"])
            or not re.fullmatch("[0-9a-f]{64}", row["sha256"])
            or row["edition"] != rendered.edition([row])):
        raise ValueError("invalid many-body manuscript locator, identity or digest")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    return read_renderings(path, HEADER, _validate, "many-body")


def read_renderings(path: Path, fields: list[str], validate, label: str) -> list[dict]:
    """Read a manifest of one pinned HTML or text file per ID."""
    seen, hashes, rows = set(), set(), []
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames != fields:
            raise ValueError(f"invalid {label} manifest header")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError(f"incomplete {label} record")
            row["bytes"] = int(row["bytes"])
            row["glyphs"] = int(row["glyphs"])
            row["edition"] = rendered.edition([row])
            validate(row)
            if row["id"] in seen or row["sha256"] in hashes:
                raise ValueError(f"duplicate {label} article or file")
            seen.add(row["id"])
            hashes.add(row["sha256"])
            rows.append(row)
    if not rows:
        raise ValueError(f"empty {label} manifest")
    return rows


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    _validate(row)
    return stage_blob(root, row, fetch, REPO, REVISION, "sources/" + row["file"])


def stage_blob(root: Path, row: dict, fetch: bool, repo: str, revision: str, name: str) -> bytes:
    """Stage a validated rendering, refusing redirects, symlinks and damaged copies."""
    size = row["bytes"]
    target = root / row["blob"]
    if root.is_symlink() or target.is_symlink():
        raise ValueError("unsafe rendering cache path")
    missing = not target.exists()
    if missing:
        if not fetch:
            raise FileNotFoundError(f"{target} missing, use --fetch")
        data = pinned_pdf._download(repo, revision, name, size)
    else:
        if not target.is_file() or target.stat().st_size != size:
            raise ValueError(f"unexpected cached file {target}")
        with target.open("rb") as stream:
            data = stream.read(size + 1)
    if (len(data) != size or hashlib.sha256(data).hexdigest() != row["sha256"]
            or hashlib.sha1(b"blob %d\0" % size + data).hexdigest() != row["blob"]):
        raise ValueError(f"size or digest mismatch in {row['file']}")
    if missing:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            staged = Path(tmp) / "verified"
            staged.write_bytes(data)
            os.link(staged, target)
    return data


def _version(ident: str, header: str, is_html: bool) -> str:
    # Extracted text frequently loses the stamp. Never borrow a version from metadata.
    revisions = {catalog.normalize_id(x) for x in rendered.HREF.findall(header)} if is_html else set()
    if is_html and not revisions:
        raise ValueError("no article link in the HTML header")
    for match in stamped.STAMP.finditer(header):
        when = re.search(r"(\d{1,2})\s*([a-z]{3})\s*((?:19|20)\d{2})$", match[0], re.I)
        if not when:
            raise ValueError("invalid stamp date")
        date(int(when[3]), MONTHS.index(when[2].lower()) + 1, int(when[1]))
        revisions.add(catalog.normalize_id(match[1]))
    if not revisions:
        return ""
    versions = {v for key, v in revisions if v}
    if {key for key, v in revisions} != {ident} or len(versions) != 1:
        raise ValueError(f"missing or conflicting revision evidence for {ident}")
    return versions.pop()


def _author(authors: list | str, opening: str, start: str) -> bool:
    tokens = [reformatted.normalize(word) for word in re.findall(r"[^\W\d_]+", start[:6000])]
    for name in authors.split(",") if isinstance(authors, str) else authors:
        words = name.split()
        if len(words) > 1:
            initials = "".join(w[0] for w in words[:-1]) + words[-1]
            if any(len(k) >= 7 and k in opening for k in
                   (reformatted.normalize(name), reformatted.normalize(initials))):
                return True
            # Metadata may have initials where the manuscript spells out a full name.
            keys = [reformatted.normalize(word) for word in words]
            if any(len(k) == 1 for k in keys[:-1]) and len("".join(keys)) >= 7:
                for i in range(len(tokens) - len(keys) + 1):
                    if tokens[i + len(keys) - 1] == keys[-1] and all(
                            k == s or len(k) == 1 and s.startswith(k)
                            for k, s in zip(keys[:-1], tokens[i:])):
                        return True
    return False


def opening(data: bytes, fmt: str) -> tuple[str, str, str, int]:
    """Extract the header, body opening, license label and substitution count."""
    if len(data) > MAX_BYTES or fmt not in {"html", "txt"}:
        raise ValueError("unexpected format or too large")
    text = data.decode("utf-8-sig")
    label = ""
    glyphs = 0
    if fmt == "html":
        header, marker, body = text.partition("<article")
        if (not marker or "ltx_document" not in body[:320] or "</article>" not in body
                or "Conversion to HTML had a Fatal" in text or "document may be truncated" in text):
            raise ValueError("missing or truncated LaTeXML article")
        # Only inspect the article opening. The passage parser visits the full body.
        parser = latexml.Body()
        parser.feed(latexml.MATH.sub(latexml._math, marker + body[:70000]))
        parser.flush()
        start = " ".join(block for _, _, block in parser.result)
        if notice := LICENSE.search(header):
            label = " ".join(html.unescape(notice[1]).split())
    else:
        # Form feeds in these layout dumps can encode individual glyphs.
        text, glyphs = documents.EXTRACTED_GLYPHS.subn("\ufffd", text)
        if glyphs > len(text) // 100:
            raise ValueError("too many control glyphs")
        if len(text.split()) < 300:
            raise ValueError("short text extraction")
        header, start = text[:12500], text[:22000]
    return header, start, label, glyphs


def match(paper: dict, start: str, *, allow_header_title: bool = False) -> str:
    """Allow a title alone only when there is independent HTML header evidence."""
    title = reformatted.normalize(paper["title"])
    opening = reformatted.normalize(start)
    title_found = len(title) >= 15 and title in opening[:1500]
    if title_found and _author(paper.get("authors", []), opening[:3000], start):
        return "title-author"
    if reformatted.abstract_match(paper.get("abstract", ""), opening):
        return "abstract"
    if allow_header_title and title_found and len(title) >= 24:
        return "title-header"
    raise ValueError(f"no matching title-author or abstract for {paper['id']}")


def identity(data: bytes, paper: dict, fmt: str) -> tuple[str, str, str, int]:
    """Require the title and an author, a long abstract match or title with HTML ID."""
    header, start, label, glyphs = opening(data, fmt)
    version = _version(paper["id"], header, fmt == "html")
    return version, match(paper, start, allow_header_title=fmt == "html"), label, glyphs


def installed(con: sqlite3.Connection, row: dict) -> bool:
    return installed_file(con, row, KEY + row["id"], REVISION, url(row), rights(row))


def installed_file(con: sqlite3.Connection, row: dict, key: str, revision: str,
                   location: str, notice: str) -> bool:
    doc = con.execute("""SELECT d.paper,d.revision,d.sha256,d.url,d.license
        FROM documents d JOIN papers p ON p.id=d.paper
        WHERE d.source=? AND d.kind='paper' AND p.deleted=0 AND d.title=p.title
        AND EXISTS (SELECT 1 FROM passages t WHERE t.source=d.source AND t.path=?)""",
        (key, row["file"])).fetchone()
    if not doc or tuple(doc) != (row["id"], revision, row["edition"], location, notice):
        return False
    files = con.execute("SELECT path,format,sha256 FROM files WHERE source=?", (key,))
    return [tuple(f) for f in files] == [(row["file"], row["file"].split(".")[-1], row["sha256"])]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    if check and (force or fetch):
        raise ValueError("read-only many-body check cannot replace or fetch")
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError(f"deleted paper {row['id']}")
    data = acquire(root, row, fetch)
    fmt = row["file"].split(".")[-1]
    if identity(data, paper, fmt) != (row["version"], row["identity"], row["license"], row["glyphs"]):
        raise ValueError(f"many-body provenance changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"many-body edition missing or mismatched for {row['id']}")
    with con:
        documents.index_text(con, iter([(row["file"], fmt, data)]), source=KEY + row["id"],
                             title=paper["title"], kind="paper", url=url(row), revision=REVISION,
                             license=rights(row), arxiv=row["id"],
                             extracted_glyphs=row["glyphs"] if fmt == "txt" else None)
        if not installed(con, row):
            raise ValueError(f"incomplete many-body parse for {row['id']}")
    return True


def main() -> None:
    run(__doc__, "manybody", read_manifest, acquire, add)


def run(description: str, folder: str, manifest, stage, ingest, *,
        formats: tuple[str, ...] = ()) -> None:
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / folder)
    parser.add_argument("--only", nargs="+", help="restrict to unversioned arXiv IDs")
    if formats:
        parser.add_argument("--format", choices=formats, help="restrict to this file format")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stage", action="store_true", help="verify the pinned cache without opening a database")
    mode.add_argument("--fetch", action="store_true", help="retrieve missing pinned files")
    mode.add_argument("--force", action="store_true", help="reparse cached files")
    mode.add_argument("--check", action="store_true", help="verify cache and database read-only")
    args = parser.parse_args()
    rows = manifest()
    if formats and args.format:
        rows = [r for r in rows if r["file"].endswith("." + args.format)]
        if not rows:
            parser.error("no records in this format")
    if args.only:
        if set(args.only) - {r["id"] for r in rows}:
            parser.error(f"unknown {folder} article")
        rows = [r for r in rows if r["id"] in args.only]
    if args.stage:
        for row in rows:
            stage(args.cache, row, fetch=True)
        print(json.dumps(dict(staged=len(rows), imported=0)))
        return
    with closing((catalog.readonly if args.check else catalog.connect)(args.db)) as con:
        added = sum(ingest(con, args.cache, row, args.force, fetch=args.fetch, check=args.check)
                    for row in rows)
    print(json.dumps(dict(verified=len(rows), imported=added)))


if __name__ == "__main__":
    main()
