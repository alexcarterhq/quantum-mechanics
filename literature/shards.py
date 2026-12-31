"""Route an arXiv ID to one pinned metadata file, including the pre-2011 categories."""

from __future__ import annotations

import argparse
import base64
import json
import sqlite3
from contextlib import closing
from pathlib import Path

from . import catalog, snapshot

ROUTES = Path(__file__).with_name("categories.json")


def _slot(ident: str) -> tuple[str, int]:
    if "/" in ident:
        return ident[:-3], int(ident[-3:])
    prefix, number = ident.split(".")
    if len(number) != (4 if prefix < "1501" else 5):
        raise ValueError(f"wrong identifier width for {prefix}")
    return prefix, int(number)


class Routing:
    """A byte per legacy identifier slot. Zero represents an unoccupied slot."""

    def __init__(self, files: list[snapshot.File], history: dict):
        self.files = {(f.mirror, f.name): f for f in files}
        self.names = sorted(f.name for f in files if f.mirror == "geiger")
        if self.names != history["files"]:
            raise ValueError("category table disagrees with the metadata inventory")
        self.months = {month: base64.b64decode(value, validate=True)
                       for month, value in history["months"].items()}

    def file(self, ident: str) -> snapshot.File:
        ident = catalog.normalize_id(ident)[0]
        month, number = _slot(ident)
        if "/" in month or month < "1101":
            slots = self.months.get(month, b"")
            code = slots[number] if number < len(slots) else 0
            if not 0 < code <= len(self.names):
                raise ValueError(f"no historical category for {ident}")
            return self.files["geiger", self.names[code - 1]]
        prefix = "" if month < "1501" else str(number // 10000)
        name = f"20{month[:2]}/{month}.{prefix}xxxx.jsonl"
        if ("arxivdb", name) not in self.files:
            raise ValueError(f"unavailable metadata file for {ident}")
        return self.files["arxivdb", name]


def load() -> Routing:
    return Routing(snapshot.read_manifest(), json.loads(ROUTES.read_text(encoding="utf-8")))


def _batches(con: sqlite3.Connection, files: list[snapshot.File]) -> dict[int, snapshot.File]:
    expected = {(f.mirror, f.url, f.checksum): f for f in files}
    result = {}
    for batch, mirror, locator, sha in con.execute("SELECT batch,label,locator,sha256 FROM batches"):
        if (mirror, locator, sha) in expected:
            result[batch] = expected[mirror, locator, sha]
    if set(result.values()) != set(files):
        raise ValueError("build a complete pinned metadata index first")
    return result


def _rows(con: sqlite3.Connection):
    return con.execute("SELECT id,batch FROM papers INDEXED BY papers_by_selection")


def history(con: sqlite3.Connection, files: list[snapshot.File]) -> dict:
    names = sorted(f.name for f in files if f.mirror == "geiger")
    codes = {batch: names.index(f.name) + 1 for batch, f in _batches(con, files).items()
             if f.mirror == "geiger"}
    months: dict[str, bytearray] = {}
    for ident, batch in _rows(con):
        if batch not in codes:
            continue
        month, n = _slot(ident)
        data = months.setdefault(month, bytearray())
        if n >= len(data):
            data.extend(bytes(n + 1 - len(data)))
        if data[n]:
            raise ValueError(f"duplicate slot {ident}")
        data[n] = codes[batch]
    return dict(files=names, months={m: base64.b64encode(months[m]).decode() for m in sorted(months)})


def verify(con: sqlite3.Connection, files: list[snapshot.File], table: dict) -> dict:
    lookup = Routing(files, table)
    batches = _batches(con, files)
    counts = dict(geiger=0, arxivdb=0)
    for ident, batch in _rows(con):
        if batch not in batches or lookup.file(ident) != batches[batch]:
            raise ValueError(f"unmatched provenance for {ident}")
        counts[batches[batch].mirror] += 1
    if sum(sum(bool(x) for x in data) for data in lookup.months.values()) != counts["geiger"]:
        raise ValueError("historical part of the table contains unexpected slots")
    return counts


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--db", type=Path, default=catalog.DEFAULT_DB)
    p.add_argument("--write", type=Path, help="regenerate a new historical mapping for comparison")
    args = p.parse_args()
    files = snapshot.read_manifest()
    with closing(catalog.readonly(args.db)) as con:
        table = history(con, files) if args.write else json.loads(ROUTES.read_text(encoding="utf-8"))
        print(json.dumps(verify(con, files, table)))
        if args.write:
            with args.write.open("x", encoding="utf-8") as stream:
                json.dump(table, stream, indent=1)
                stream.write("\n")


if __name__ == "__main__":
    main()
