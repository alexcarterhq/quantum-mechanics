"""Resumable arXiv metadata import using one transaction per source file or OAI page."""

from __future__ import annotations

import csv
import gzip
import hashlib
import json
import lzma
import re
import sqlite3
import sys
import zlib
from collections.abc import Iterator
from datetime import date
from decimal import Decimal
from itertools import islice
from pathlib import Path

from .snapshot import CACHE, OBSERVED, read_manifest

DEFAULT_DB = CACHE / "quantum.sqlite"
ARXIV = re.compile(r"(?P<id>(?:\d{4}\.\d{4,5}|[A-Za-z.-]+/\d{7}))(?P<v>v[1-9]\d*)?")
# A deliberately broad queue for reading. These matches do not adjudicate relevance.
TERMS = (
    "quantum mechanic", "quantum theory", "quantum measurement", "quantum dynam",
    "quantum system", "quantum state", "quantum observable", "quantum entangl",
    "quantum channel", "density matrix", "density operator", "projection-valued measure",
    "positive operator-valued", "born rule", "born's rule", "lüders", "luders rule",
    "schrödinger", "schrodinger", "schroedinger", "schr\\\"odinger", "heisenberg uncertainty",
    "uncertainty principle", "uncertainty relation", "canonical commutation",
    "self-adjoint operator", "spectral theorem", "stone's theorem", "wave function",
    "wavefunction", "harmonic oscillator", "hydrogen atom", "infinite square well",
    "stern-gerlach", "stern–gerlach", "pauli matrices", "pauli exclusion", "spin precession",
    "larmor precession", "rabi oscillation", "spin-1/2", "spin 1/2", "bell inequality",
    "bell inequalities", "bell state", "nonrelativistic quantum", "non-relativistic quantum",
)
# Source identifiers and physical source locations are separate. A batch is exactly
# one file/page. Distinct batches can contain the same article, e.g. after a retry.
SCHEMA = """
CREATE TABLE IF NOT EXISTS batches (
    batch INTEGER PRIMARY KEY,
    label TEXT NOT NULL, locator TEXT NOT NULL, observed TEXT NOT NULL, sha256 TEXT NOT NULL,
    rows_seen INTEGER NOT NULL DEFAULT 0, rows_kept INTEGER NOT NULL DEFAULT 0,
    UNIQUE(label, locator, observed, sha256)
);
CREATE TABLE IF NOT EXISTS papers (
    id TEXT PRIMARY KEY, title TEXT NOT NULL, categories TEXT NOT NULL,
    details BLOB NOT NULL, version TEXT NOT NULL, reason TEXT NOT NULL,
    deleted INTEGER NOT NULL, batch INTEGER NOT NULL REFERENCES batches(batch)
) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS papers_by_selection ON papers (reason, deleted, batch);
CREATE TABLE IF NOT EXISTS harvests (
    name TEXT PRIMARY KEY, started TEXT NOT NULL, token TEXT, datestamp TEXT,
    complete INTEGER NOT NULL, pages INTEGER NOT NULL, last_response TEXT
);
CREATE TABLE IF NOT EXISTS imports (
    batch INTEGER PRIMARY KEY REFERENCES batches(batch),
    offset INTEGER NOT NULL, lines INTEGER NOT NULL, complete INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS documents (
    source TEXT PRIMARY KEY, title TEXT NOT NULL, kind TEXT NOT NULL,
    url TEXT NOT NULL, revision TEXT NOT NULL, license TEXT NOT NULL,
    paper TEXT, sha256 TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS documents_by_paper ON documents(paper);
CREATE TABLE IF NOT EXISTS bulk_members (
    archive_sha256 TEXT NOT NULL, ordinal INTEGER NOT NULL, path TEXT NOT NULL,
    paper TEXT, status TEXT NOT NULL, detail TEXT NOT NULL, source TEXT, document_sha256 TEXT,
    PRIMARY KEY(archive_sha256, ordinal)
);
CREATE TABLE IF NOT EXISTS files (
    source TEXT NOT NULL REFERENCES documents(source) ON DELETE CASCADE,
    path TEXT NOT NULL, format TEXT NOT NULL, sha256 TEXT NOT NULL,
    PRIMARY KEY(source, path)
);
CREATE TABLE IF NOT EXISTS passages (
    source TEXT NOT NULL, path TEXT NOT NULL, locator TEXT NOT NULL,
    kind TEXT NOT NULL, content TEXT NOT NULL,
    FOREIGN KEY(source, path) REFERENCES files(source, path) ON DELETE CASCADE,
    PRIMARY KEY(source, path, locator)
);
CREATE TABLE IF NOT EXISTS citations (
    source TEXT NOT NULL, path TEXT NOT NULL, locator TEXT NOT NULL, paper TEXT NOT NULL,
    FOREIGN KEY(source, path, locator)
        REFERENCES passages(source, path, locator) ON DELETE CASCADE,
    PRIMARY KEY(source, path, locator, paper)
);
CREATE INDEX IF NOT EXISTS citations_by_paper ON citations(paper);
"""

# An article import and its generation change commit (or roll back) together.
# Independent writers, including ordinary SQL clients, hit the same triggers.
# Random tokens distinguish copies of the same database edited separately.
_PAPER_TRIGGERS = {
    f"article_stamp_{op.lower()}": (
        f"CREATE TRIGGER article_stamp_{op.lower()} AFTER {op} ON papers "
        "BEGIN UPDATE article_stamp SET token=randomblob(24) WHERE id=1; END"
    )
    for op in ("INSERT", "DELETE", "UPDATE")
}
SCHEMA += """
CREATE TABLE IF NOT EXISTS article_stamp (
    id INTEGER PRIMARY KEY CHECK(id=1),
    token BLOB NOT NULL CHECK(length(token)=24)
);
INSERT OR IGNORE INTO article_stamp VALUES(1,randomblob(24));
""" + "\n".join(sql.replace("CREATE TRIGGER ", "CREATE TRIGGER IF NOT EXISTS ") + ";"
             for sql in _PAPER_TRIGGERS.values())


def paper_generation(con: sqlite3.Connection) -> tuple[int, str] | None:
    """Return a change token only if the complete tracking schema is active."""
    actual = dict(con.execute("SELECT name,sql FROM sqlite_schema "
                              "WHERE type='trigger' AND tbl_name='papers'"))
    if any(actual.get(name) != sql for name, sql in _PAPER_TRIGGERS.items()):
        return None
    if not con.execute("SELECT 1 FROM sqlite_schema WHERE type='table' "
                       "AND name='article_stamp'").fetchone():
        return None
    stamp = con.execute("SELECT token FROM article_stamp WHERE id=1").fetchone()
    if not stamp or not isinstance(stamp[0], bytes) or len(stamp[0]) != 24:
        return None
    # Include schema changes in case a trigger was dropped and then restored.
    return con.execute("PRAGMA schema_version").fetchone()[0], stamp[0].hex()


def connect(db: Path = DEFAULT_DB) -> sqlite3.Connection:
    db.parent.mkdir(parents=True, exist_ok=True)
    con = sqlite3.connect(db, timeout=120)
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA page_size=16384")
    con.execute("PRAGMA foreign_keys=ON")
    con.execute("PRAGMA journal_mode=WAL")
    con.execute("PRAGMA cache_size=-65536")
    con.executescript(SCHEMA)
    return con


def readonly(db: Path = DEFAULT_DB) -> sqlite3.Connection:
    """Use a single existing snapshot without initializing or migrating the catalog."""
    con = sqlite3.connect(db.resolve().as_uri() + "?mode=ro", uri=True)
    con.row_factory = sqlite3.Row
    con.execute("BEGIN")
    return con


def normalize_id(value: str) -> tuple[str, str]:
    match = ARXIV.fullmatch(re.sub(r"^arxiv:\s*", "", value.strip(), flags=re.I))
    if not match:
        raise ValueError(f"invalid arXiv identifier {value!r}")
    return match["id"], match["v"] or ""


def select(categories: str, title: str, abstract: str) -> str:
    if "quant-ph" in categories.split():
        return "quant-ph"
    text = (title + "\n" + abstract).lower()
    if any(term in text for term in TERMS):
        return "keyword"
    return ""


def article(record: dict, batch: int) -> tuple:
    """Normalize Kaggle, the GitHub mirrors and arXivRaw into one article row."""
    ident, version = normalize_id(record["id"])
    if record.get("deleted"):
        return ident, "", "", zlib.compress(b"{}"), version, "", 1, batch

    def clean(x: str) -> str:
        return " ".join(x.split())

    title = clean(record["title"])
    cats = record["categories"]
    if isinstance(cats, str):
        cats = cats.replace(",", " ").split()
    categories = " ".join(dict.fromkeys(cats))
    if not title or not categories:
        raise ValueError(f"missing title or categories for {ident}")
    abstract = clean(record.get("abstract") or "")
    fields = {k: record[k] for k in ("authors", "versions", "license", "doi",
                                      "created", "updated", "update_date") if record.get(k)}
    if fields.get("versions"):
        version = fields["versions"][-1]["version"]
        if not re.fullmatch(r"v[1-9]\d*", version):
            raise ValueError(f"invalid version for {ident}")
    fields["abstract"] = abstract
    details = zlib.compress(json.dumps(fields, ensure_ascii=False,
                                       separators=(",", ":")).encode(), level=2)
    return ident, title, categories, details, version, select(categories, title, abstract), 0, batch


def get_article(con: sqlite3.Connection, ident: str) -> dict:
    row = con.execute(
        """SELECT id, title, categories, details, version, reason, deleted,
                  label, locator, observed, sha256 FROM papers JOIN batches USING(batch)
           WHERE id=?""", (normalize_id(ident)[0],)
    ).fetchone()
    if row is None:
        raise ValueError(f"article not indexed: {ident}")
    result = dict(row)
    result.update(json.loads(zlib.decompress(result.pop("details"))))
    result["sources"] = [dict(item) for item in con.execute(
        "SELECT source,revision,url,license,sha256 FROM documents WHERE paper=? ORDER BY source",
        (result["id"],))]
    result["cited_by"] = [dict(item) for item in con.execute(
        """SELECT source,path,locator FROM citations WHERE paper=?
           ORDER BY source,path,locator""", (result["id"],))]
    return result


def json_records(path: Path, lines, start: int = 0) -> Iterator[dict]:
    for number, line in enumerate(lines, start + 1):
        if line.strip():
            try:
                record = json.loads(line)
            except json.JSONDecodeError as e:
                raise ValueError(f"{path.name}:{number}: {e}") from e
            if not isinstance(record, dict):
                raise ValueError(f"{path.name}:{number}: expected one JSON object")
            yield record


def open_json(path: Path):
    opener = {".gz": gzip.open, ".xz": lzma.open}.get(path.suffix, open)
    return opener(path, "rb")


def json_rows(path: Path) -> Iterator[dict]:
    with open_json(path) as f:
        yield from json_records(path, f)


def geiger_id(raw: str) -> str:
    """Restore leading/trailing zeros lost when some TSV chunks were cast to float."""
    if "/" in raw:
        return raw
    month, _, fraction = raw.partition(".")
    if not month.isdigit() or not fraction.isdigit():
        raise ValueError(f"unexpected Geiger arXiv ID {raw!r}")
    month = month.zfill(4)
    width = 4 if month < "1501" else 5
    if len(fraction) > width:
        value = Decimal(raw)
        canonical = f"{value:.{width}f}"
        if abs(value - Decimal(canonical)) > Decimal("1e-8"):
            raise ValueError(f"ambiguous Geiger arXiv ID {raw!r}")
        fraction = canonical.partition(".")[2]
    return f"{month}.{fraction.ljust(width, '0')}"


def geiger_rows(path: Path) -> Iterator[dict | None]:
    """Geiger's category files include cross-posts and overlapping category names."""
    category = path.name.removesuffix(".tsv.xz")
    csv.field_size_limit(8 * 1024 * 1024)
    with lzma.open(path, "rt", encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t", strict=True):
            if row["primary_cat"] != category:
                yield None
                continue
            ident = geiger_id(row["arxiv_id"])
            # Use identifier month, not submission date. They can straddle a year.
            if "/" not in ident and ident[:4] >= "1101":
                yield None
                continue
            yield {
                "id": ident, "title": row["title"], "authors": row["author_text"],
                "categories": row["categories"], "abstract": row["abstract"],
                "created": row["created"], "updated": row["updated"], "doi": row["doi"],
            }


def store_batch(con: sqlite3.Connection, label: str, locator: str, observed: str,
                sha256: str, records: Iterator[dict | None]) -> int:
    """Caller owns the transaction. A failed or interrupted file never marks itself done."""
    observed = date.fromisoformat(observed).isoformat()
    cursor = con.execute(
        "INSERT OR IGNORE INTO batches(label,locator,observed,sha256) VALUES (?,?,?,?)",
        (label, locator, observed, sha256),
    )
    if not cursor.rowcount:
        return 0
    return write_rows(con, cursor.lastrowid, records)


def write_rows(con: sqlite3.Connection, batch: int, records: Iterator[dict | None]) -> int:
    seen = kept = 0

    def values():
        nonlocal seen, kept
        for record in records:
            seen += 1
            if record is not None:
                kept += 1
                yield article(record, batch)

    con.executemany(
        """INSERT INTO papers VALUES (?,?,?,?,?,?,?,?)
           ON CONFLICT(id) DO UPDATE SET
             title=excluded.title, categories=excluded.categories, details=excluded.details,
             version=excluded.version, reason=excluded.reason, deleted=excluded.deleted,
             batch=excluded.batch
           WHERE (SELECT observed FROM batches WHERE batch=excluded.batch) >=
                 (SELECT observed FROM batches WHERE batch=papers.batch)""", values(),
    )
    con.execute("""UPDATE batches SET rows_seen=rows_seen+?, rows_kept=rows_kept+?
                   WHERE batch=?""", (seen, kept, batch))
    return kept


def load_json(con: sqlite3.Connection, path: Path, name: str, observed: str,
              checksum: str | None = None, *, chunk_rows: int = 10_000) -> int:
    """Import a multi-gigabyte snapshot with a verified file and transactional cursor."""
    if chunk_rows < 1:
        raise ValueError("chunk size must be positive")
    observed = date.fromisoformat(observed).isoformat()
    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if checksum is not None and checksum != digest:
        raise ValueError("metadata SHA-256 mismatch")
    key = name, path.name, observed, digest
    state = con.execute(
        """SELECT i.batch,i.offset,i.lines,i.complete FROM batches b LEFT JOIN imports i USING(batch)
           WHERE label=? AND locator=? AND observed=? AND sha256=?""", key).fetchone()
    # Records from the original single-transaction importer need no cursor.
    if state and state["complete"] != 0:
        return 0
    batch, offset, lines, _ = state or (None, 0, 0, 0)
    total = 0
    with open_json(path) as f:
        f.seek(offset)
        while True:
            chunk = list(islice(f, chunk_rows))
            done = len(chunk) < chunk_rows
            with con:
                if batch is None:
                    batch = con.execute(
                        "INSERT INTO batches(label,locator,observed,sha256) VALUES (?,?,?,?)",
                        key).lastrowid
                    con.execute("INSERT INTO imports VALUES(?,0,0,0)", (batch,))
                updated = con.execute(
                    """UPDATE imports SET offset=?, lines=?, complete=?
                       WHERE batch=? AND offset=? AND complete=0""",
                    (f.tell(), lines + len(chunk), int(done), batch, offset))
                if not updated.rowcount:
                    raise ValueError("another importer changed this snapshot, restart the command")
                total += write_rows(con, batch, json_records(path, chunk, lines))
            if done:
                return total
            lines += len(chunk)
            offset = f.tell()


def mirror(con: sqlite3.Connection, offline: bool, manifest: Path | None = None) -> int:
    """Fetch and verify unprocessed shards, then commit one shard at a time."""
    inventory = read_manifest(manifest) if manifest else read_manifest()
    total = 0
    for i, entry in enumerate(inventory, 1):
        date_seen = OBSERVED[entry.mirror]
        if con.execute(
            """SELECT 1 FROM batches
               WHERE label=? AND locator=? AND observed=? AND sha256=?""",
            (entry.mirror, entry.url, date_seen, entry.checksum),
        ).fetchone():
            continue
        file = entry.fetch(offline)
        rows = geiger_rows(file.path) if entry.mirror == "geiger" else json_rows(file.path)
        with con:
            count = store_batch(con, file.mirror, file.url, date_seen, file.checksum, rows)
        total += count
        print(f"{i}/{len(inventory)} {file.name}: {count} rows", file=sys.stderr, flush=True)
    return total
