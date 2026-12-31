"""Plan and resume a directory of authorized local arXiv PDF or TeX shards."""

from __future__ import annotations

import json
import re
import sqlite3
import stat
import zlib
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from . import bulk
from .catalog import normalize_id
from .report import READING

# This table is only initialized for a real directory import. A row is a
# completion hint. The durable provenance remains in bulk_members.
RECEIPTS = """CREATE TABLE IF NOT EXISTS bulk_shards (
    filename TEXT PRIMARY KEY, md5sum TEXT NOT NULL, file_signature TEXT NOT NULL,
    archive_sha256 TEXT NOT NULL, members INTEGER NOT NULL
)"""
MONTH = r"[0-9]{2}(?:0[1-9]|1[0-2])"


@dataclass
class Shard:
    entry: bulk.Entry
    month: str
    file_signature: str
    candidates: int = 0
    without_text: int = 0

    def includes(self, ident: str) -> bool:
        first, last = self.entry.first, self.entry.last
        return (ident.split("/")[-1][:4] == self.month
                and (not bulk.bounded(self.month, first, last)
                     or len(ident) != len(first) or first <= ident <= last))


def _signature(path: Path, entry: bulk.Entry) -> str:
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"expected a regular archive file for {entry.filename}")
    if info.st_size != entry.size:
        raise ValueError(f"archive size differs from manifest for {entry.filename}")
    return json.dumps(bulk.signature(info))


def _local(directory: Path, manifest: Path, pdf: bool, month: str | None,
           requested: set[str]) -> tuple[list[Shard], int]:
    """Manifest strings never supply directory components."""
    if month is not None and not re.fullmatch(MONTH, month):
        raise ValueError("use a four-digit archive month YYMM")
    kind = "pdf" if pdf else "src"
    pattern = re.compile(rf"arXiv_{kind}_({MONTH})_[0-9]+\.tar")
    known = set()
    result = []
    local = {p.name: p for p in directory.iterdir() if pattern.fullmatch(p.name)}
    for element in bulk.source_manifest(manifest, pdf=pdf):
        entry = bulk.Entry.parse(element, pdf)
        match = pattern.fullmatch(entry.filename)
        if not match or entry.filename in known:
            raise ValueError(f"invalid or duplicate manifest filename {entry.filename}")
        known.add(entry.filename)
        if entry.filename not in local or (month and month != match[1]):
            continue
        shard = Shard(entry, match[1], "")
        if requested and not any(shard.includes(ident) for ident in requested):
            continue
        shard.file_signature = _signature(local[entry.filename], entry)
        result.append(shard)
    if not local.keys() & known:
        raise ValueError(f"no local arXiv_{kind} shards match this manifest")
    return result, len(local.keys() - known)


def _rank(con: sqlite3.Connection, shards: list[Shard], requested: set[str],
          all_indexed: bool, metadata_license: str | None) -> None:
    """Keep one month of modern IDs in memory. Scan the old subject IDs only once."""
    if requested:
        missing = {ident for ident in requested if not con.execute(
            "SELECT 1 FROM documents WHERE paper=?", (ident,)).fetchone()}
        for s in shards:
            s.candidates = sum(s.includes(ident) for ident in requested)
            s.without_text = sum(s.includes(ident) for ident in missing)
    else:
        by_month = defaultdict(list)
        for shard in shards:
            by_month[shard.month].append(shard)
        columns = "details" if metadata_license else "NULL"
        selection = "1" if all_indexed else READING
        sql = f"""SELECT id, NOT EXISTS(SELECT 1 FROM documents WHERE paper=papers.id), {columns}
                  FROM papers WHERE deleted=0 AND {selection} AND """

        def eligible(condition, params=()):
            for ident, missing, blob in con.execute(sql + condition, params):
                if metadata_license and json.loads(zlib.decompress(blob)).get("license") != metadata_license:
                    continue
                yield ident, missing

        # Legacy subject sequences are incomparable. Their whole month is
        # an estimate for every shard, never a reason to discard a local file.
        old = Counter()
        old_missing = Counter()
        if any(month < "0704" or month >= "91" for month in by_month):
            for ident, missing in eligible("id >= 'A'"):
                month = ident[-7:-3]
                old[month] += 1
                old_missing[month] += missing
        for month, entries in by_month.items():
            ids = []
            gaps = []
            for ident, missing in eligible("id>=? AND id<? ORDER BY id", (month + ".", month + "/")):
                ids.append(ident)
                if missing:
                    gaps.append(ident)
            widths = {len(ident) for ident in ids}
            for s in entries:
                first, last = s.entry.first, s.entry.last
                if widths == {len(first)} and bulk.bounded(month, first, last):
                    s.candidates = bisect_right(ids, last) - bisect_left(ids, first)
                    s.without_text = bisect_right(gaps, last) - bisect_left(gaps, first)
                else:
                    s.candidates = len(ids) + old[month]
                    s.without_text = len(gaps) + old_missing[month]
    shards.sort(key=lambda s: (-s.without_text, -s.candidates, s.entry.filename))


def _completed(con: sqlite3.Connection, shard: Shard, pdf: bool, all_indexed: bool,
               metadata_license: str | None, retry_failed: bool) -> dict | None:
    """Skip file I/O only for complete coverage that still satisfies today's queue."""
    prior = con.execute("""SELECT archive_sha256,members FROM bulk_shards
        WHERE filename=? AND md5sum=? AND file_signature=?""",
        (shard.entry.filename, shard.entry.md5, shard.file_signature)).fetchone()
    if not prior:
        return None
    digest, members = prior
    counts, examples = Counter(), []
    for row in con.execute("""SELECT b.path,b.status,b.source,b.paper,b.detail,d.revision,d.sha256,
            d.sha256=b.document_sha256 AND d.paper=b.paper AS current
            FROM bulk_members b LEFT JOIN documents d ON b.source=d.source
            WHERE b.archive_sha256=?""", (digest,)):
        status = row["status"]
        if status == "indexed":
            if not row["current"]:
                return None
            if pdf:
                if not bulk._cached_pdf_version(con, row, row["paper"], ""):
                    return None
            elif bulk._cached_tex_version(con, row, row["paper"], None) is None:
                return None
            counts["already_indexed"] += 1
            continue
        if status == "failed":
            if retry_failed:
                return None
        elif status in {"not_selected", "deleted", "metadata_missing", "license_unmatched"}:
            if status != bulk.metadata(con, row["paper"], all_indexed, metadata_license)[0]:
                return None
        else:
            return None
        counts[status] += 1
        if status != "not_selected" and len(examples) < 20:
            examples.append({"member": row["path"], "status": status, "detail": row["detail"]})
    if sum(counts.values()) != members:
        return None
    return {"archive_sha256": digest, "counts": dict(counts), "scanned_to_end": True,
            "issues_sample": examples, "requested_not_seen": []}


def run(con: sqlite3.Connection, directory: Path, manifest: Path, *, pdf: bool = False,
        all_indexed: bool = False, papers: list[str] | None = None,
        metadata_license: str | None = None, month: str | None = None,
        limit: int | None = None, retry_failed: bool = False, plan: bool = False,
        rehash: bool = False, progress: Callable[[str], None] | None = None) -> dict:
    """Rank available shards, verify before parsing and commit a receipt after each full scan."""
    if limit is not None and limit <= 0:
        raise ValueError("limit must be positive")
    if all_indexed and papers:
        raise ValueError("choose either specific papers or all indexed records")
    if metadata_license is not None and not metadata_license.strip():
        raise ValueError("metadata license cannot be empty")
    wanted = {normalize_id(p) for p in papers or ()}
    requested = {ident for ident, _ in wanted}
    todo, unlisted = _local(directory, manifest, pdf, month, requested)
    _rank(con, todo, requested, all_indexed, metadata_license)
    summary = {"mode": "pdf" if pdf else "src", "local_candidates": len(todo),
               "candidate_bytes": sum(s.entry.size for s in todo), "unlisted_local_files": unlisted,
               "shards": []}
    if plan:
        summary["shards"] = [{"filename": s.entry.filename, "bytes": s.entry.size,
                              "candidate_ids": s.candidates, "without_text": s.without_text}
                             for s in todo]
        summary["no_candidate"] = sorted(i + v for i, v in wanted if not any(s.includes(i) for s in todo))
        return summary

    con.execute(RECEIPTS)
    counts, examples = Counter(), []
    absent = {ident + version for ident, version in wanted}
    complete = True
    for index, shard in enumerate(todo, 1):
        if limit is not None and counts["indexed"] >= limit:
            complete = False
            break
        entry = shard.entry
        path = directory / entry.filename
        if progress:
            progress(f"{index}/{len(todo)} {entry.filename}, {shard.without_text} possible new papers")
        if _signature(path, entry) != shard.file_signature:
            raise ValueError(f"file changed since planning {entry.filename}")
        result = None if rehash or wanted else _completed(
            con, shard, pdf, all_indexed, metadata_license, retry_failed)
        resumed = result is not None
        if not resumed:
            result = bulk.ingest(con, path, manifest=entry, all_indexed=all_indexed, papers=papers,
                                 metadata_license=metadata_license, retry_failed=retry_failed, pdf=pdf,
                                 limit=None if limit is None else limit - counts["indexed"])
            if _signature(path, entry) != shard.file_signature:
                raise ValueError(f"file changed during import {entry.filename}")
            if not wanted and result["scanned_to_end"] and result["counts"]:
                with con:
                    con.execute("INSERT OR REPLACE INTO bulk_shards VALUES(?,?,?,?,?)",
                                (entry.filename, entry.md5, shard.file_signature,
                                 result["archive_sha256"], sum(result["counts"].values())))
        counts.update(result["counts"])
        absent.intersection_update(result["requested_not_seen"])
        for issue in result["issues_sample"][:20 - len(examples)]:
            examples.append({"archive": entry.filename, **issue})
        summary["shards"].append({"filename": entry.filename, "reused_receipt": resumed,
                                  "archive_sha256": result["archive_sha256"], "counts": result["counts"],
                                  "scanned_to_end": result["scanned_to_end"]})
        if not result["scanned_to_end"]:
            complete = False
            break
    return dict(summary, scanned_to_end=complete, counts=dict(counts),
                requested_not_seen=sorted(absent), issues_sample=examples)
