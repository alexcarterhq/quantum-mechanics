"""Check the content of a clean replay of the pinned manuscript collection.

The rows contain locally parsed material. Emit only counts and digests.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sqlite3
from contextlib import closing
from pathlib import Path

from literature.catalog import DEFAULT_DB, readonly

TABLES = {"documents": 1, "files": 2, "passages": 3, "citations": 4}
REFERENCE = Path(__file__).with_name("digests.json")


def summarize(con: sqlite3.Connection) -> dict:
    """Canonical JSON Lines in primary-key order, independent of SQLite page layout."""
    output = {}
    for table, nkeys in TABLES.items():
        order = ",".join(str(i) for i in range(1, nkeys + 1))
        count, digest = 0, hashlib.sha256()
        for row in con.execute(f"SELECT * FROM {table} ORDER BY {order}"):
            encoded = json.dumps(tuple(row), ensure_ascii=False, separators=(",", ":"))
            digest.update(encoded.encode("utf-8") + b"\n")
            count += 1
        output[table] = {"rows": count, "sha256": digest.hexdigest()}
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--check", action="store_true",
                        help="require the exact pinned editions and extraction results")
    options = parser.parse_args()
    with closing(readonly(options.db)) as con:
        result = summarize(con)
    print(json.dumps(result, indent=2))
    if options.check:
        expected = json.loads(REFERENCE.read_text(encoding="utf-8"))
        different = [key for key in TABLES if result[key] != expected.get(key)]
        if different:
            parser.error("snapshot differs in " + ", ".join(different)
                         + ". Check extra editions, PDF extractor version and citation metadata.")


if __name__ == "__main__":
    main()
