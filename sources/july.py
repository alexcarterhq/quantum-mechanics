"""Verify a screened set of July 2023 arXiv manuscripts in a public TeX archive."""

from __future__ import annotations

import json
import re
import sqlite3
from datetime import datetime
from pathlib import Path

from literature import catalog, documents
from . import manybody, proofs, reformatted, rendered

KEY = "july/"
MANIFEST = Path(__file__).with_suffix(".jsonl")
REPO = "ndthanh308/IntroDS_LAB"
REVISION = "0a6d15f17c06ef1d7351b02db23bf92c33332864"
BASE = "23127538_data"
RIGHTS = ("Archived arXiv TeX for local research. Rights remain with the original holders. "
          "No blanket redistribution license verified.")
MAX_FILES = 48
MAX_BYTES = 3 * 1024**2
META_BYTES = 128 * 1024


def folder(row: dict) -> str:
    name = row["id"].replace(".", "-")
    return f"{BASE}/{name}/tex/{name}{row['release']}"


def url(row: dict) -> str:
    return f"https://github.com/{REPO}/tree/{REVISION}/{folder(row)}"


def _part(part: dict, metadata: bool = False) -> None:
    if (not isinstance(part, dict) or set(part) != {"file", "bytes", "blob", "sha256"}
            or type(part["bytes"]) is not int
            or not 0 < part["bytes"] <= (META_BYTES if metadata else MAX_BYTES)
            or not isinstance(part["file"], str)
            or not re.fullmatch(r"[a-f0-9]{40}", part["blob"])
            or not re.fullmatch(r"[a-f0-9]{64}", part["sha256"])):
        raise ValueError("invalid July file pin")
    name = part["file"]
    if metadata:
        if name != "metadata.json":
            raise ValueError("invalid July metadata filename")
    elif (not re.fullmatch(r"[-a-zA-Z0-9._ +(),/]{1,235}\.(tex|bbl)", name)
          or any(not p or p.startswith(".") or p != p.strip() for p in name.split("/"))):
        raise ValueError("unsafe July source path")


def _validate(row: dict) -> None:
    fields = {"id", "release", "main", "identity", "metadata", "files", "edition"}
    if (not isinstance(row, dict) or set(row) != fields
            or not re.fullmatch(r"2307\.1[0-9]{4}", row["id"])
            or not re.fullmatch(r"v[1-9][0-9]?", row["release"])
            or row["identity"] not in {"title-author", "abstract"}
            or not isinstance(row["files"], list) or not 0 < len(row["files"]) <= MAX_FILES):
        raise ValueError("invalid July edition or file count")
    _part(row["metadata"], True)
    for part in row["files"]:
        _part(part)
    names = [p["file"] for p in row["files"]]
    if (sorted(set(names)) != names or row["main"] not in names or not row["main"].endswith(".tex")
            or sum(p["bytes"] for p in row["files"]) > MAX_BYTES
            or rendered.edition(row["files"]) != row["edition"]):
        raise ValueError("inconsistent July source set or edition digest")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    rows, ids, roots = [], set(), set()
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            row = json.loads(line)
            _validate(row)
            main = next(p["sha256"] for p in row["files"] if p["file"] == row["main"])
            if row["id"] in ids or main in roots:
                raise ValueError("duplicate July ID or main manuscript")
            ids.add(row["id"])
            roots.add(main)
            rows.append(row)
    if not rows:
        raise ValueError("empty July dataset")
    return rows


def _metadata(info: dict, row: dict) -> None:
    """Check the archive's internal chronology without inferring an arXiv version."""
    if (not isinstance(info, dict) or info.get("arxiv_id") != row["id"]
            or not isinstance(info.get("authors"), list) or not info["authors"]
            or not isinstance(info.get("revised_dates"), list)
            or len(info["revised_dates"]) + 1 != int(row["release"][1:])
            or not all(isinstance(v, str) and v.strip() for v in
                       [info.get("title"), info.get("submission_date"), *info["authors"],
                        *info["revised_dates"]])):
        raise ValueError("July metadata disagrees with the archive locator")
    dates = [datetime.fromisoformat(d) for d in [info["submission_date"], *info["revised_dates"]]]
    # The initial submission can precede the arXiv announcement month.
    if any(d.tzinfo is None for d in dates) or dates != sorted(set(dates)):
        raise ValueError("inconsistent July metadata dates")


def acquire(root: Path, row: dict, fetch: bool = False) -> tuple[dict, dict[str, bytes]]:
    """Read only pinned members as data. No TeX input, package or external link is followed."""
    _validate(row)
    path = folder(row)
    sidecar = path.split("/tex/")[0] + "/metadata.json"
    info = json.loads(manybody.stage_blob(root, row["metadata"], fetch, REPO, REVISION, sidecar))
    _metadata(info, row)
    files = {}
    for part in row["files"]:
        name = part["file"]
        files[name] = manybody.stage_blob(root, part, fetch, REPO, REVISION, path + "/" + name)
        if b"\0" in files[name] or files[name].lstrip().startswith(b"%PDF-"):
            raise ValueError(f"binary data in July source {name}")
    return info, files


def identity(info: dict, data: bytes, paper: dict) -> str:
    """Independently check catalog to sidecar and catalog to manuscript identity."""
    normalize = reformatted.normalize
    authors = paper["authors"]
    names = authors.split(",") if isinstance(authors, str) else authors
    common = {normalize(n) for n in names} & {normalize(n) for n in info["authors"]}
    if (paper["id"] != info["arxiv_id"] or normalize(info["title"]) != normalize(paper["title"])
            or not common - {""}):
        raise ValueError(f"July title or author disagreement for {paper['id']}")
    _, text = documents.decode(data, "tex", "main manuscript")
    # A commented-out title, author or document skeleton is not evidence.
    cleaned = "\n".join(documents.TEX_COMMENTS.sub("", line) for line in text.splitlines())
    # Treat the literal TeX command for capital delta like Unicode Δ in the catalog.
    cleaned = re.sub(r"\\Delta(?![A-Za-z])", "Δ", cleaned)
    return proofs.identity(cleaned.encode(), paper)


def _format(name: str) -> str:
    return "bib" if name.endswith(".bbl") else "tex"


def installed(con: sqlite3.Connection, row: dict) -> bool:
    source = KEY + row["id"]
    doc = con.execute("""SELECT d.paper,d.revision,d.sha256,d.url,d.license
        FROM documents d JOIN papers p ON p.id=d.paper
        WHERE d.source=? AND d.kind='paper' AND p.deleted=0 AND d.title=p.title
        AND EXISTS (SELECT 1 FROM passages t WHERE t.source=d.source AND t.path=?)""",
        (source, row["main"])).fetchone()
    if not doc or tuple(doc) != (row["id"], REVISION, row["edition"], url(row), RIGHTS):
        return False
    parts = con.execute("SELECT path,format,sha256 FROM files WHERE source=? ORDER BY path", (source,))
    return [tuple(f) for f in parts] == [
        (p["file"], _format(p["file"]), p["sha256"]) for p in row["files"]]


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    if check and (fetch or force):
        raise ValueError("read-only July check cannot fetch or replace")
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError(f"deleted article {row['id']}")
    info, files = acquire(root, row, fetch)
    if identity(info, files[row["main"]], paper) != row["identity"]:
        raise ValueError(f"July source identity changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"July edition missing or mismatched for {row['id']}")
    with con:
        members = ((name, _format(name), data) for name, data in files.items())
        documents.index_text(con, members, source=KEY + row["id"], title=paper["title"],
                             kind="paper", url=url(row), revision=REVISION,
                             license=RIGHTS, arxiv=row["id"])
        if not installed(con, row):
            raise ValueError(f"incomplete July manuscript parse for {row['id']}")
    return True


def main() -> None:
    manybody.run(__doc__, "july", read_manifest, acquire, add)


if __name__ == "__main__":
    main()
