"""Read indexed book and lecture passages at their original file coordinates."""
from __future__ import annotations

import argparse
import json
import re
import sqlite3
from contextlib import closing
from pathlib import Path, PurePosixPath
from urllib.parse import quote

from literature import catalog
from . import rendered

SPAN = re.compile(r"L([1-9][0-9]*)(?:-L([1-9][0-9]*))?")


def registry() -> dict[str, dict]:
    rows = json.loads(Path(__file__).with_name("reading.json").read_text(encoding="utf-8"))
    return {r["source"]: r for r in rows if r["kind"] in {"book", "notes"} and not r.get("arxiv")}


def _span(loc: str) -> tuple[int, int]:
    match = SPAN.fullmatch(loc)
    if not match or int(match[1]) > int(match[2] or match[1]):
        raise ValueError("expected a line or ascending range such as L39 or L39-L42")
    return int(match[1]), int(match[2] or match[1])


def read(con: sqlite3.Connection, source: str, *, path: str | None = None,
         lines: str | None = None, headings: bool = False, contains: str | None = None,
         limit: int = 10, offset: int = 0) -> dict:
    """Resolve a line or range against whole overlapping blocks of an indexed edition."""
    if limit < 1 or offset < 0 or lines and not path:
        raise ValueError("use positive --limit, nonnegative --offset and a --path for --lines")
    wanted = _span(lines) if lines else None
    entry = registry().get(source)
    if entry is None:
        raise ValueError(f"unknown book or lecture source {source}")
    doc = con.execute("SELECT title,kind,revision,license,sha256 FROM documents"
                      " WHERE source=? AND paper IS NULL", (source,)).fetchone()
    if doc is None:
        raise ValueError(f"load this edition first using python3 -m sources --fetch --only {source}")
    files = {row[0]: row[1] for row in con.execute(
        "SELECT path,sha256 FROM files WHERE source=? ORDER BY path", (source,))}
    if (tuple(doc) != tuple(entry[k] for k in ("title", "kind", "revision", "license", "sha256"))
            or rendered.edition([dict(file=k, sha256=v) for k, v in files.items()]) != entry["sha256"]):
        raise ValueError(f"edition or file manifest mismatch for {source}")
    if path and path not in files:
        raise ValueError(f"unknown file in {source}")
    passages, skipped = [], 0
    for filename, loc, kind, text in con.execute("""
            SELECT path,locator,kind,content FROM passages WHERE source=?
            AND (? IS NULL OR path=?) AND (NOT ? OR kind='heading') ORDER BY rowid""",
            (source, path, path, headings)):
        if wanted:
            first, last = _span(loc)
            if first > wanted[1] or last < wanted[0]:
                continue
        if headings:
            text = text.split("\n", 1)[0]
        if contains and contains.casefold() not in text.casefold():
            continue
        if skipped < offset:
            skipped += 1
            continue
        root = PurePosixPath(entry["root"])
        relative = root if root.name == filename else root / filename
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError("unexpected source path")
        address = f"https://github.com/{entry['repo']}/blob/{entry['revision']}/{quote(str(relative))}"
        passages.append(dict(path=filename, locator=loc, kind=kind, content=text,
                             sha256=files[filename], url=address + "#" + loc))
        if len(passages) > limit:
            break
    return dict(source=source, title=entry["title"], author=entry["author"], license=entry["license"],
                revision=entry["revision"], edition_sha256=entry["sha256"], passages=passages[:limit],
                next_offset=offset + limit if len(passages) > limit else None)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", choices=sorted(registry()))
    parser.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    parser.add_argument("--path", help="one relative path from the edition")
    parser.add_argument("--lines", help="L39 or L39-L42, returns whole overlapping blocks")
    parser.add_argument("--headings", action="store_true", help="show chapter and section headings")
    parser.add_argument("--contains", help="case-insensitive literal text in the block")
    parser.add_argument("--limit", type=int, default=10)
    parser.add_argument("--offset", type=int, default=0)
    args = vars(parser.parse_args())
    with closing(catalog.readonly(args.pop("db"))) as con:
        try:
            print(json.dumps(read(con, **args), indent=2, ensure_ascii=False))
        except ValueError as exc:
            parser.error(str(exc))


if __name__ == "__main__":
    main()
