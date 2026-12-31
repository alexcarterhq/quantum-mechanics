"""Optional contentless FTS5 cache. Read records from a single source snapshot."""

from __future__ import annotations

import hashlib
import json
import os
import re
import sqlite3
import tempfile
import zlib
from collections.abc import Callable
from contextlib import closing
from pathlib import Path
from urllib.parse import quote

from . import catalog
from .report import claims
from .topics import SELECTED

APP_ID = 0x514D4654  # QMFT
VERSION = 1
TOKENIZER = "unicode61 remove_diacritics 2"
ALL_ARTICLES = "SELECT id,title,details FROM papers WHERE deleted=0 ORDER BY id"
STALE = "missing or stale search index, rerun python3 -m literature index with matching --db and --all"


def location(db: Path, all_articles: bool = False) -> Path:
    return db.with_name(db.name + (".fts-all.sqlite" if all_articles else ".fts.sqlite"))


def signature(db: Path, all_articles: bool = False) -> str:
    """Track article changes for --all, or use file stats for a mixed or legacy index."""
    parts = [str(db), sqlite3.sqlite_version, VERSION, TOKENIZER, ALL_ARTICLES if all_articles else SELECTED]
    if all_articles:
        with closing(catalog.readonly(db)) as con:
            generation = catalog.paper_generation(con)
        if generation is not None:
            parts.append(("article_stamp", *generation))
            return hashlib.sha256(json.dumps(parts).encode()).hexdigest()
    for path in (db, Path(str(db) + "-wal")):
        try:
            st = path.stat()
        except FileNotFoundError:
            if path == db:
                raise
            continue
        if st.st_size:
            parts.append((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns))
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


def _unchanged(db: Path, expected: str, all_articles: bool) -> None:
    if signature(db, all_articles) != expected:
        raise ValueError("catalog changed during operation, retry with a stable source")


def _open(path: Path) -> sqlite3.Connection:
    if not path.is_file():
        raise ValueError(STALE)
    cache = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
    try:
        if cache.execute("PRAGMA application_id").fetchone()[0] != APP_ID:
            raise ValueError(f"unrecognized search sidecar: {path}")
    except Exception:
        cache.close()
        raise
    return cache


def _populate(source: sqlite3.Connection, cache: sqlite3.Connection, stamp: str,
              all_articles: bool, progress: Callable[[str], None]) -> tuple[int, int]:
    # This database is temporary until all checks pass. Neither schema nor pragmas
    # below are applied to the source database.
    cache.executescript(f"""
        PRAGMA journal_mode=OFF;
        PRAGMA synchronous=OFF;
        PRAGMA cache_size=-24576;
        PRAGMA application_id={APP_ID};
        CREATE TABLE receipt(signature TEXT, abstracts INTEGER, passages INTEGER);
        CREATE TABLE keys(id TEXT NOT NULL);
        CREATE VIRTUAL TABLE abstracts USING fts5(title,body,content='',tokenize='{TOKENIZER}');
    """)
    n = m = 0
    rows = source.execute(ALL_ARTICLES if all_articles else SELECTED.format(month=""))
    with cache:
        while batch := rows.fetchmany(256):
            cache.executemany("INSERT INTO keys(rowid,id) VALUES(?,?)",
                              ((i, r[0]) for i, r in enumerate(batch, n + 1)))
            cache.executemany("INSERT INTO abstracts(rowid,title,body) VALUES(?,?,?)", (
                (i, r[1], json.loads(zlib.decompress(r[2]))["abstract"])
                for i, r in enumerate(batch, n + 1)
            ))
            n += len(batch)
            if n % 131_072 == 0:
                progress(f"Indexed {n:,} titles and abstracts")
        progress(f"Finished {n:,} titles and abstracts")
        tables = {"abstracts": n}
        if not all_articles:
            # Row IDs never leave the cache API. A changed source invalidates this mapping.
            cache.execute(f"CREATE VIRTUAL TABLE passages USING fts5(title,body,content='',tokenize='{TOKENIZER}')")
            cache.executemany("INSERT INTO passages(rowid,body) VALUES(?,?)",
                              source.execute("SELECT rowid,content FROM passages ORDER BY rowid"))
            m = source.execute("SELECT count(*) FROM passages").fetchone()[0]
            tables["passages"] = m
            progress(f"Finished {m:,} passages")
        for table, expected in tables.items():
            progress(f"Checking {table}")
            cache.execute(f"INSERT INTO {table}({table}) VALUES('integrity-check')")
            if cache.execute(f"SELECT count(*) FROM {table}").fetchone()[0] != expected:
                raise ValueError(f"incomplete {table} search index")
        cache.execute("INSERT INTO receipt VALUES(?,?,?)", (stamp, n, m))
    return n, m


def build(db: Path, force: bool = False, *, all_articles: bool = False,
          progress: Callable[[str], None] | None = None) -> dict:
    """Construct a sibling cache, then atomically replace an earlier cache."""
    db = db.resolve(strict=True)
    target = location(db, all_articles)
    stamp = signature(db, all_articles)

    def checkpoint(message: str) -> None:
        _unchanged(db, stamp, all_articles)
        if progress:
            progress(message)

    if target.is_symlink():
        raise ValueError(f"refusing symbolic link for search sidecar: {target}")
    if target.exists():
        with closing(_open(target)) as cache:
            old, n, m = cache.execute("SELECT * FROM receipt").fetchone()
            if not force and old == stamp:
                return {"index": str(target), "rebuilt": False, "abstracts": n, "passages": m,
                        "bytes": target.stat().st_size}
    with tempfile.TemporaryDirectory(dir=db.parent, prefix=".qm-fts-") as folder:
        temp = Path(folder) / "new.sqlite"
        with closing(catalog.readonly(db)) as source, closing(sqlite3.connect(temp)) as cache:
            n, m = _populate(source, cache, stamp, all_articles, checkpoint)
        with temp.open("rb") as data:
            os.fsync(data.fileno())
        _unchanged(db, stamp, all_articles)
        os.replace(temp, target)
    return {"index": str(target), "rebuilt": True, "abstracts": n, "passages": m,
            "bytes": target.stat().st_size}


def verified_version(record: dict, versions: dict) -> str | None:
    """Look up a version by the actual file hash, path and unversioned ID.

    The catalog, the enclosing directory and the PDF may describe
    different revisions of the same article.
    """
    family = record["source"].partition("/")[0]
    if family in {"research", "preprint"}:
        if family not in versions:
            from sources import preprints, research
            archive = preprints if family == "preprint" else research
            versions[family] = {
                (archive.KEY + r["id"], r["id"], archive.PINS[r["repo"]][1], r["edition"],
                 r["file"], r["sha256"]): r["version"]
                for r in archive.read_manifest() if r["version"]
            }
        return versions[family].get((record["source"], record["id"], record["revision"],
                                     record["edition_sha256"], record["path"], record["sha256"]))
    if family == "manybody":
        if family not in versions:
            from sources import manybody
            versions[family] = {
                (manybody.KEY + r["id"], r["id"], manybody.REVISION, r["edition"],
                 r["file"], r["sha256"]): r["version"]
                for r in manybody.read_manifest() if r["version"]
            }
        return versions[family].get((record["source"], record["id"], record["revision"],
                                     record["edition_sha256"], record["path"], record["sha256"]))
    if family == "archive":
        if family not in versions:
            from sources import archives
            versions[family] = {
                (archives.KEY + r["id"], r["id"], archives.PINS[r["repo"]][1], r["sha256"],
                 f["file"], f["sha256"]): r["version"]
                for r in archives.read_manifest() if r["identity"] == "stamp" for f in r["files"]
            }
        return versions[family].get((record["source"], record["id"], record["revision"],
                                     record["edition_sha256"], record["path"], record["sha256"]))
    if family in {"publisher", "proof"}:
        if family not in versions:
            from sources import manuscripts
            parts = manuscripts.read_manifest()
            versions[family] = {
                (name, e["arxiv"], e["revision"], e["sha256"], f["file"], f["sha256"]): e["version"]
                for name, e in manuscripts.editions().items() if e.get("version")
                and name.startswith(family + "/")
                for f in parts[name]
            }
        return versions[family].get((record["source"], record["id"], record["revision"],
                                     record["edition_sha256"], record["path"], record["sha256"]))
    if family in {"rendered", "paper-pdf", "collection", "lab"}:
        if family not in versions:
            if family == "rendered":
                from sources.rendered import read_manifest
                versions[family] = {(ident, r["file"], r["sha256"]): r["version"]
                                    for ident, rows in read_manifest().items() for r in rows}
            elif family in {"collection", "lab"}:
                if family == "collection":
                    from sources.collections import read_manifest
                else:
                    from sources.labs import read_manifest
                versions[family] = {(r["id"], r["file"], r["sha256"]): r["version"]
                                    for r in read_manifest() if r["identity"] == "stamp"}
            else:
                from sources.stamped import read_manifest
                versions[family] = {(r["id"], r["folder"] + ".pdf", r["sha256"]): r["version"]
                                    for r in read_manifest() if r["identity"] == "stamp"}
        return versions[family].get((record["id"], record["path"], record["sha256"]))
    return None


def _link(record: dict, versions: dict) -> str:
    """Keep exact source coordinates even when there is no public fragment URL."""
    url = record["file_url"]
    if url.startswith("https://github.com/") and "/tree/" in url:
        url = url.replace("/tree/", "/blob/", 1).rstrip("/") + "/" + quote(record["path"])
        record["file_url"] = url
    loc = record["locator"]
    if record["source"].startswith("publisher/") and url.endswith(".tar.gz"):
        return url  # The member name and line range are local to the archive.
    if re.fullmatch(r"L\d+-L\d+", loc) and url.startswith("https://github.com/"):
        return url + "#" + loc
    version = verified_version(record, versions)
    if version:
        ident = record["id"] + version
        if record["format"] == "html" and loc.startswith("#"):
            return f"https://arxiv.org/html/{ident}#" + quote(re.sub(r"~\d+$", "", loc[1:]))
        if record["format"] == "pdf":
            url = f"https://arxiv.org/pdf/{ident}"
    if record["format"] == "pdf" and re.fullmatch(r"p\d+", loc):
        if url.startswith("https://github.com/") and "/blob/" in url:
            url = url.replace("github.com/", "raw.githubusercontent.com/", 1).replace("/blob/", "/", 1)
        return url.partition("#")[0] + "#page=" + loc[1:]
    if record["format"] == "html" and loc.startswith("#"):
        if url.startswith("https://github.com/") and "/blob/" in url:
            return url.partition("#")[0]  # The viewer has no HTML element anchors.
        return url.partition("#")[0] + "#" + quote(re.sub(r"~\d+$", "", loc[1:]))
    return url


def _overlaps(item: dict, claim: dict) -> bool:
    """A search hit overlaps a reviewed passage only in the same pinned file."""
    if any(item[k] != claim[k] for k in ("source", "path", "revision", "sha256")):
        return False
    if "edition_sha256" in claim and (item["edition_sha256"] != claim["edition_sha256"]
                                      or item["id"] != claim["paper"]):
        return False
    if "locators" in claim:
        ident = claim.get("paper", Path(item["path"]).stem)
        return item["id"] == ident and item["locator"] in claim["locators"]
    span = re.fullmatch(r"L(\d+)-L(\d+)", item["locator"])
    return bool(span and int(span[1]) <= claim["lines"][1] and claim["lines"][0] <= int(span[2]))


def _snippet(render: sqlite3.Connection, query: str, title: str | None, body: str) -> str:
    # Re-tokenize only the final hits. The on-disk index contains no source bodies.
    i = render.execute("INSERT INTO hit(title,body) VALUES(?,?)", (title, body)).lastrowid
    row = render.execute(
        "SELECT snippet(hit,1,'‹','›',' … ',32) FROM hit WHERE rowid=? AND hit MATCH ?", (i, query)
    ).fetchone()
    if not row:
        raise ValueError(STALE)
    return " ".join(row[0].split())[:520]


def _hits(cache: sqlite3.Connection, db: sqlite3.Connection, render: sqlite3.Connection,
          table: str, query: str, source: str | None, limit: int) -> list[dict]:
    # Restrict to the row range of the requested edition before ranking. Verify
    # the exact source key on each hit even for manually interleaved databases.
    params = [query]
    where = ""
    if source:
        lo, hi = db.execute("SELECT min(rowid),max(rowid) FROM passages WHERE source=?",
                            (source,)).fetchone()
        if lo is None:
            return []
        where = " AND rowid BETWEEN ? AND ?"
        params.extend((lo, hi))
    sql = (f"SELECT rowid FROM {table} WHERE {table} MATCH ? AND rank MATCH 'bm25(4,1)'"
           + where + " ORDER BY rank,rowid")
    if not source:
        sql += " LIMIT ?"
        params.append(limit)
    results, versions = [], {}
    ledger = claims() if table == "passages" else []
    for (key,) in cache.execute(sql, params):
        if table == "abstracts":
            ident = cache.execute("SELECT id FROM keys WHERE rowid=?", (key,)).fetchone()[0]
            row = db.execute("""SELECT id,version,title,categories,details,
                                EXISTS(SELECT 1 FROM documents WHERE paper=p.id) AS local_text
                                FROM papers p WHERE id=? AND deleted=0""", (ident,)).fetchone()
            if not row:
                raise ValueError(STALE)
            item = dict(row)
            item["local_text"] = bool(item["local_text"])
            item["url"] = f"https://arxiv.org/abs/{ident}{item['version']}"
            text = json.loads(zlib.decompress(item.pop("details")))["abstract"]
            item["excerpt"] = _snippet(render, query, item["title"], text)
        else:
            row = db.execute("""SELECT d.paper AS id,d.title,p.source,p.path,p.locator,p.kind,
                                d.revision,d.sha256 AS edition_sha256,f.sha256,f.format,d.url AS file_url,p.content
                                FROM passages p JOIN documents d USING(source)
                                JOIN files f USING(source,path) WHERE p.rowid=?""", (key,)).fetchone()
            if not row:
                raise ValueError(STALE)
            if source and source != row["source"]:
                continue
            item = dict(row)
            item["url"] = _link(item, versions)
            item["overlapping_claims"] = [c["id"] for c in ledger if _overlaps(item, c)]
            item.pop("edition_sha256")
            item["excerpt"] = _snippet(render, query, None, item.pop("content"))
        results.append(item)
        if len(results) == limit:
            break
    return results


def find(db: Path, query: str, *, scope: str | None = None, source: str | None = None,
         limit: int = 5, expr: bool = False, all_articles: bool = False) -> dict:
    """Return independently ranked papers and/or passage evidence."""
    db = db.resolve(strict=True)
    if all_articles:
        if source or scope not in {None, "abstracts"}:
            raise ValueError("--all covers titles and abstracts. Omit it for passage search")
        scope = "abstracts"
    scope = scope or ("passages" if source else "both")
    if scope not in {"abstracts", "passages", "both"} or (source and scope != "passages"):
        raise ValueError("choose abstracts, passages, or both. --source applies only to passages")
    if not query.strip() or "\x00" in query or not 1 <= limit <= 100:
        raise ValueError("supply a nonempty query and a limit from 1 to 100")
    if not expr:
        query = " ".join('"' + w.replace('"', '""') + '"' for w in query.split())
    stamp = signature(db, all_articles)
    with closing(_open(location(db, all_articles))) as cache, closing(catalog.readonly(db)) as source_db, \
            closing(sqlite3.connect(":memory:")) as render:
        if cache.execute("SELECT signature FROM receipt").fetchone() != (stamp,):
            raise ValueError(STALE)
        render.execute(f"CREATE VIRTUAL TABLE hit USING fts5(title,body,tokenize='{TOKENIZER}')")
        tables = ("abstracts", "passages") if scope == "both" else (scope,)
        result = {t: _hits(cache, source_db, render, t, query, source, limit) for t in tables}
        _unchanged(db, stamp, all_articles)
        return result
