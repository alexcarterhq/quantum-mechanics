"""Index an authorized local arXiv source or PDF tar without extracting it to disk."""

from __future__ import annotations

import gzip
import hashlib
import io
import json
import os
import re
import sqlite3
import stat
import subprocess
import tarfile
import zlib
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from xml.etree import ElementTree

from . import arxiv_pdf
from .catalog import get_article, normalize_id
from .documents import MAX_TEXT_BYTES, index_text
from .report import READING

MAX_GZIP = 32 * 1024**2
MAX_PDF = MAX_TEXT_BYTES
MAX_EXPANDED = 64 * 1024**2
MAX_FILES = 4096
MAX_MEMBERS = 100_000
MAX_HEADER = 64 * 1024


class _ArchiveReader(io.BufferedReader):
    """Bound even tar extension records, which tarfile reads before yielding a member."""

    header_remaining: int | None = None

    def __init__(self, raw, total_size: int):
        super().__init__(raw)
        self.total_size = total_size

    def read(self, size=-1):
        if not 0 <= size <= MAX_TEXT_BYTES + io.DEFAULT_BUFFER_SIZE:
            raise ValueError("oversized or unbounded outer tar read")
        if self.header_remaining is not None:
            self.header_remaining -= size
            if self.header_remaining < 0:
                raise ValueError("tar header chain exceeds size limit")
        return super().read(size)


class _Header(tarfile.TarInfo):
    """Limit chained PAX/GNU records and reject a silent end at a corrupt header."""

    @classmethod
    def fromtarfile(cls, archive):
        raw = archive.fileobj
        if raw.header_remaining is not None:  # Recursive call on older Pythons.
            return super().fromtarfile(archive)
        raw.header_remaining = MAX_HEADER
        try:
            info = super().fromtarfile(archive)
            if info.size < 0 or info.offset_data + info.size > raw.total_size:
                raise ValueError("tar member extends past the archive")
            if len(archive.pax_headers) > 128:
                raise ValueError("too many global PAX fields")
            return info
        except tarfile.EOFHeaderError:
            # TarFile.next silently accepts nonzero data after a zero block.
            raw.header_remaining = None
            if raw.read(512) != bytes(512) or any(chunk.strip(b"\0") for chunk in
                                                  iter(lambda: raw.read(1024**2), b"")):
                raise ValueError("invalid tar end marker or trailing data") from None
            raise
        except tarfile.HeaderError as exc:
            raise tarfile.ReadError("invalid or truncated tar header") from exc
        finally:
            raw.header_remaining = None


def _open_local(path: Path) -> _ArchiveReader:
    """Never follow an archive symlink or block reading a named pipe."""
    def opener(name, flags):
        return os.open(name, flags | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0))

    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError("expected a regular local archive")
    raw = open(path, "rb", buffering=0, opener=opener)
    info = os.fstat(raw.fileno())
    if not stat.S_ISREG(info.st_mode):
        raw.close()
        raise ValueError("expected a regular local archive")
    return _ArchiveReader(raw, info.st_size)


@dataclass(frozen=True)
class Entry:
    """One independently trusted local arXiv inventory record."""
    filename: str
    size: int
    md5: str
    first: str
    last: str

    @classmethod
    def parse(cls, element: ElementTree.Element, pdf: bool) -> Entry:
        if (any(len(element.findall(field)) != 1 for field in ("filename", "size", "md5sum"))
                or any(len(element.findall(field)) > 1 for field in ("first_item", "last_item"))):
            raise ValueError("invalid or ambiguous archive manifest entry")
        name, size, md5, first, last = (element.findtext(field, "").strip()
                                        for field in ("filename", "size", "md5sum", "first_item", "last_item"))
        name = name.removeprefix("pdf/" if pdf else "src/")
        if (not re.fullmatch(r"[-A-Za-z0-9_.]+\.tar", name)
                or not re.fullmatch(r"[0-9]{1,18}", size) or not int(size)
                or not re.fullmatch(r"[0-9a-fA-F]{32}", md5)):
            raise ValueError("invalid archive name, byte count or MD5 checksum")
        return cls(name, int(size), md5.lower(), first, last)


def source_manifest(manifest: Path, *, pdf: bool = False) -> list[ElementTree.Element]:
    """Read a local publisher inventory without expanding declared entities."""
    with manifest.open("rb") as metadata:
        xml = metadata.read(64 * 1024**2 + 1)
    if len(xml) > 64 * 1024**2 or b"<!DOCTYPE" in xml.upper() or b"\x00" in xml:
        raise ValueError("invalid archive manifest")
    try:
        root = ElementTree.fromstring(xml)
    except ElementTree.ParseError as e:
        raise ValueError("invalid archive manifest XML") from e
    expected = "arXivPDF" if pdf else "arXivSRC"
    if root.tag != expected:
        raise ValueError(f"expected {expected} manifest")
    return root.findall("file")


def manifest_entry(manifest: Path, filename: str, *, pdf: bool = False) -> Entry:
    prefix = "pdf/" if pdf else "src/"
    matches = [f for f in source_manifest(manifest, pdf=pdf)
               if f.findtext("filename", "").strip() in {filename, prefix + filename}]
    if len(matches) != 1:
        raise ValueError("expected one matching file in archive manifest")
    return Entry.parse(matches[0], pdf)


def _verify(raw, entry: Entry | None) -> str:
    """Compute the receipt SHA-256 and verify transfer integrity in one pass."""
    if entry and os.fstat(raw.fileno()).st_size != entry.size:
        raise ValueError("archive size differs from manifest")
    sha = hashlib.sha256()
    md5 = hashlib.md5(usedforsecurity=False) if entry else None
    for chunk in iter(lambda: raw.read(1024**2), b""):
        sha.update(chunk)
        if md5:
            md5.update(chunk)
    if entry and (raw.tell() != entry.size or md5.hexdigest() != entry.md5):
        raise ValueError("archive checksum differs from manifest")
    raw.seek(0)
    return sha.hexdigest()


def bounded(yymm: str, first: str, last: str) -> bool:
    return (len(first) == len(last) and first <= last
            and all(re.fullmatch(rf"{yymm}\.[0-9]{{4,5}}", v) for v in (first, last)))


def locate(con: sqlite3.Connection, paper: str, manifest: Path | None = None, *,
           pdf: bool = False) -> dict:
    """Identify possible tar files, without retrieving any articles or claiming authorization."""
    row = get_article(con, paper)
    ident = row["id"]
    yymm = ident.split("/")[-1][:4]
    kind = "pdf" if pdf else "src"
    matches = []
    for entry in source_manifest(manifest, pdf=pdf) if manifest else ():
        filename = entry.findtext("filename", "").strip()
        if not re.fullmatch(rf"(?:{kind}/)?arXiv_{kind}_{yymm}_\d+\.tar", filename):
            continue
        first, last = (entry.findtext(key, "").strip() for key in ("first_item", "last_item"))
        # Legacy archives have separate sequences per subject. Never assume an
        # ordering across them. Only apply well-formed numeric bounds.
        numeric = bounded(yymm, first, last) and len(ident) == len(first)
        if numeric and not first <= ident <= last:
            continue
        matches.append({"filename": filename, "first": first, "last": last,
                        "match": "numeric range" if numeric else "month only",
                        "bytes": int(entry.findtext("size", "0"))})
    return {
        "id": ident, "title": row["title"], "version": row["version"],
        "selected": bool(not row["deleted"] and (row["reason"] or row["cited_by"] or row["sources"])),
        "article": f"https://arxiv.org/abs/{ident}", "metadata_license": row.get("license"),
        "local_editions": row["sources"],
        ("pdf_glob" if pdf else "source_glob"): f"arXiv_{kind}_{yymm}_*.tar",
        "manifest_candidates": matches if manifest else None,
        "bulk_guide": "https://info.arxiv.org/help/bulk_data_s3.html",
        "notice": "Check availability and rights for the specific version before use.",
    }


def safe_name(member: tarfile.TarInfo) -> PurePosixPath:
    name = member.name
    path = PurePosixPath(name)
    if (len(name) > 4096 or any(len(part) > 255 for part in path.parts)
            or path.is_absolute() or ".." in path.parts or "\\" in name or ":" in name
            or any(not c.isprintable() for c in name)
            or (not member.isdir() and not member.isfile()) or member.issparse()
            or member.size < 0 or (not path.parts and not member.isdir())):
        raise ValueError("unsafe archive path or member type")
    return path


def identifier(path: PurePosixPath, *, pdf: bool = False) -> tuple[str, str]:
    if pdf and path.suffix != ".pdf":
        raise ValueError("expected a PDF member")
    if not pdf and path.suffix != ".gz":
        raise ValueError("expected a gzip source member")
    stem = path.stem if pdf else path.stem.removesuffix(".tar").removesuffix(".tex")
    if legacy := re.fullmatch(r"([A-Za-z.-]+)(\d{7}(?:v\d+)?)", stem):
        stem = f"{legacy[1]}/{legacy[2]}"
    elif re.fullmatch(r"\d{7}(?:v\d+)?", stem):
        stem = f"{path.parent.name}/{stem}"
    if not stem or not stem.isascii() or not stem[0].isalnum() or ".." in stem:
        raise ValueError("invalid archive member identifier")
    return normalize_id(stem)


def read_member(archive: tarfile.TarFile, member: tarfile.TarInfo, limit: int) -> bytes:
    if member.size > limit:
        raise ValueError("archive member exceeds size limit")
    with archive.extractfile(member) as stream:
        data = stream.read(member.size + 1)
    if len(data) != member.size:
        raise ValueError("archive member size mismatch")
    return data


def tex_files(payload: bytes) -> Iterator[tuple[str, str, bytes]]:
    with gzip.GzipFile(fileobj=io.BytesIO(payload)) as stream:
        data = stream.read(MAX_EXPANDED + 1)
    if len(data) > MAX_EXPANDED:
        raise ValueError("decompressed source exceeds size limit")
    try:
        reader = _ArchiveReader(io.BytesIO(data), len(data))
        nested = tarfile.open(fileobj=reader, mode="r:", tarinfo=_Header)
    except tarfile.ReadError:
        if (b"\x00" in data or data.lstrip().startswith(b"%PDF")
                or not re.search(rb"\\(?:documentclass|documentstyle|begin|def|title|input|bye)\b", data)):
            raise ValueError("no recognizable TeX source")
        yield "main.tex", "tex", data
        return
    names = set()
    size = 0
    with nested:
        for i, member in enumerate(nested, 1):
            if i > MAX_FILES:
                raise ValueError("too many nested members")
            path = safe_name(member)
            if member.isdir():
                continue
            if path in names:
                raise ValueError("duplicate source path")
            names.add(path)
            if path.suffix.lower() not in {".tex", ".bib"}:
                continue
            content = read_member(nested, member, MAX_EXPANDED - size)
            if b"\x00" in content:
                raise ValueError("binary data in text file")
            size += len(content)
            yield str(path), path.suffix[1:].lower(), content
    if not any(p.suffix.lower() == ".tex" for p in names):
        raise ValueError("no .tex files in source bundle")


def _pdf_name(ident: str, version: str) -> str:
    return ident.replace("/", "") + version + ".pdf"


def _cached_pdf_version(con: sqlite3.Connection, receipt: sqlite3.Row, ident: str,
                        claimed: str) -> str | None:
    """Recover a verified stamp from a matching archive and document receipt."""
    match = re.fullmatch(r"(v[1-9]\d*) sha256:([0-9a-f]{64})", receipt["revision"])
    if not match or (claimed and match[1] != claimed):
        return None
    version, digest = match.groups()
    if receipt["source"] != f"bulk-pdf:{ident}{version}:{digest}":
        return None
    # A stale document or an empty text extraction must trigger a fresh parse.
    found = con.execute("""SELECT 1 FROM files f WHERE source=? AND path=?
        AND format='pdf' AND sha256=? AND EXISTS
        (SELECT 1 FROM passages p WHERE p.source=f.source AND p.path=f.path)""",
        (receipt["source"], _pdf_name(ident, version), digest)).fetchone()
    return version if found else None


def _cached_tex_version(con: sqlite3.Connection, receipt: sqlite3.Row, ident: str,
                        claimed: str | None) -> str | None:
    """A partial file loss must not be masked by the old document hash."""
    match = re.fullmatch(r"(?:(v[1-9]\d*) )?sha256:([0-9a-f]{64})", receipt["revision"])
    if not match:
        return None
    version = match[1] or ""
    source = receipt["source"]
    if ((claimed is not None and version != claimed)
            or source != f"bulk:{ident}{version}:{match[2]}"):
        return None
    # Mirror documents.index_text's file digest in insertion order.
    check = hashlib.sha256()
    for name, digest in con.execute(
            "SELECT path,sha256 FROM files WHERE source=? ORDER BY rowid", (source,)):
        check.update(json.dumps([name, digest], ensure_ascii=False).encode() + b"\n")
    if check.hexdigest() != receipt["sha256"] or not con.execute(
            "SELECT 1 FROM passages WHERE source=?", (source,)).fetchone():
        return None
    return version


def metadata(con: sqlite3.Connection, ident: str, include_all: bool,
             license_filter: str | None) -> tuple[str, str]:
    """Return the first unmet condition or the title of an eligible paper."""
    data = "details" if license_filter else "NULL"
    row = con.execute(f"SELECT title,deleted,{READING},{data} FROM papers WHERE id=?",
                      (ident,)).fetchone()
    if row is None:
        return "metadata_missing", ""
    if row[1]:
        return "deleted", ""
    if not row[2] and not include_all:
        return "not_selected", ""
    if license_filter and json.loads(zlib.decompress(row[3])).get("license") != license_filter:
        return "license_unmatched", ""
    return "", row[0]


def _duplicate(con: sqlite3.Connection, ident: str, version: str, digest: str,
               pdf: bool) -> tuple[str, str, str] | None:
    """Require an existing trusted receipt for identical bytes and compatible identity."""
    for row in con.execute("""SELECT d.source,d.revision,d.sha256 FROM documents d
        WHERE d.paper=? AND substr(d.revision,-64)=?
        AND EXISTS (SELECT 1 FROM bulk_members b WHERE b.source=d.source
           AND b.status='indexed' AND b.paper=d.paper AND b.document_sha256=d.sha256)
        AND EXISTS (SELECT 1 FROM passages p WHERE p.source=d.source)""", (ident, digest)):
        if pdf:
            stamped = _cached_pdf_version(con, row, ident, version)
            if stamped:
                return stamped, row["source"], row["sha256"]
        elif _cached_tex_version(con, row, ident, version) is not None:
            return version, row["source"], row["sha256"]
    return None


def signature(info: os.stat_result) -> tuple[int, ...]:
    """An optimization for already verified local files, never an integrity check."""
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def _matches(ident: str, version: str, wanted: set[tuple[str, str]],
             absent: set[tuple[str, str]]) -> bool:
    """Record exact matches only when the member's version is known."""
    if not wanted:
        return True
    matches = wanted.intersection(((ident, version), (ident, "")))
    absent.difference_update(matches)
    return bool(matches)


def ingest(con: sqlite3.Connection, path: Path, expected: str | None = None, *,
           manifest: Path | Entry | None = None, all_indexed: bool = False,
           papers: list[str] | None = None, metadata_license: str | None = None,
           limit: int | None = None, retry_failed: bool = False, pdf: bool = False) -> dict:
    """Revisit selection misses on resume. Only a committed document earns a checkpoint."""
    if limit is not None and limit <= 0:
        raise ValueError("limit must be positive")
    if all_indexed and papers:
        raise ValueError("choose either specific papers or all indexed records")
    if metadata_license is not None and not metadata_license.strip():
        raise ValueError("metadata license cannot be empty")
    wanted = {normalize_id(p) for p in papers or ()}
    requested_ids = {ident for ident, _ in wanted}
    absent = wanted.copy()
    counts = Counter()
    examples = []
    complete = True
    pending = []

    def flush_misses():
        # Most members of an all-category shard miss the reading queue. A
        # power loss may discard a small batch of these inexpensive decisions.
        # Keep successful documents and parsing failures individually durable.
        if pending:
            with con:
                con.executemany("INSERT OR REPLACE INTO bulk_members VALUES(?,?,?,?,?,?,NULL,NULL)",
                                pending)
            pending.clear()

    with _open_local(path) as raw:
        signature_before = signature(os.fstat(raw.fileno()))
        entry = manifest if isinstance(manifest, Entry) else None
        if manifest is not None and entry is None:
            entry = manifest_entry(manifest, path.name, pdf=pdf)
        if entry is not None and entry.filename != path.name:
            raise ValueError("incorrect archive manifest filename")
        if entry is None and expected is None:
            kind = "arXivPDF" if pdf else "arXivSRC"
            raise ValueError(f"a trusted SHA-256 or {kind} manifest is required")
        digest = _verify(raw, entry)
        if expected is not None and digest != expected.lower():
            raise ValueError("bulk archive SHA-256 mismatch")
        if signature_before != signature(os.fstat(raw.fileno())):
            raise ValueError("bulk archive changed during verification")
        con.execute("CREATE INDEX IF NOT EXISTS bulk_by_source ON bulk_members(source) WHERE source IS NOT NULL")
        with tarfile.open(fileobj=raw, mode="r:", tarinfo=_Header) as archive:
            # The outer tar is seekable. Skip unselected payloads and discard
            # cached headers, since we never resolve links or look up by name.
            for i, member in enumerate(iter(archive.next, None), 1):
                archive.members.clear()
                if i > MAX_MEMBERS:
                    raise ValueError("too many outer archive members")
                if limit is not None and counts["indexed"] >= limit:
                    complete = False
                    break
                receipt = con.execute(
                    """SELECT b.status,b.detail,b.paper,b.source,d.revision,d.sha256,
                       d.sha256=b.document_sha256 AND d.paper=b.paper AS current
                       FROM bulk_members b LEFT JOIN documents d ON d.source=b.source
                       WHERE archive_sha256=? AND ordinal=?""", (digest, i)
                ).fetchone()
                ident = None
                detail = ""
                name = member.name[:4096].encode("utf-8", "backslashreplace").decode()
                try:
                    filename = safe_name(member)
                    if member.isdir():
                        continue
                    ident, version = identifier(filename, pdf=pdf)
                    if pdf:
                        # PDFs often omit vN in the filename. Apply the ID filter
                        # before reading and the exact revision after checking the stamp.
                        if wanted and (ident not in requested_ids or
                                       version and (ident, "") not in wanted
                                       and (ident, version) not in wanted):
                            counts["outside_request"] += 1
                            continue
                        absent.discard((ident, ""))
                    elif not _matches(ident, version, wanted, absent):
                        counts["outside_request"] += 1
                        continue
                    if receipt and receipt["paper"] == ident:
                        if receipt["status"] == "indexed" and receipt["current"]:
                            check = _cached_pdf_version if pdf else _cached_tex_version
                            cached = check(con, receipt, ident, version)
                            if cached is not None:
                                matched = _matches(ident, cached, wanted, absent)
                                counts["already_indexed" if matched else "outside_request"] += 1
                                continue
                        if receipt["status"] == "failed" and not retry_failed:
                            raise ValueError(receipt["detail"])
                    status, title = metadata(con, ident, all_indexed or bool(wanted), metadata_license)
                    if not status:
                        data = read_member(archive, member, MAX_PDF if pdf else MAX_GZIP)
                        if signature_before != signature(os.fstat(raw.fileno())):
                            raise OSError("bulk archive changed while reading a member")
                        member_sha = hashlib.sha256(data).hexdigest()
                        duplicate = _duplicate(con, ident, version, member_sha, pdf)
                        if duplicate:
                            cached, key, document_hash = duplicate
                            if not _matches(ident, cached, wanted, absent):
                                counts["outside_request"] += 1
                                continue
                            with con:
                                con.execute("INSERT OR REPLACE INTO bulk_members VALUES(?,?,?,?,?,?,?,?)",
                                            (digest, i, name, ident, "indexed", "", key, document_hash))
                            counts["duplicate"] += 1
                            continue
                        if pdf:
                            version = arxiv_pdf.check_stamp(data, ident, version)
                            if not _matches(ident, version, wanted, absent):
                                counts["outside_request"] += 1
                                continue
                            files = iter([(_pdf_name(ident, version), "pdf", data)])
                            url = arxiv_pdf.address(ident, version)
                        else:
                            files = tex_files(data)
                            url = f"https://arxiv.org/abs/{ident}{version}"
                        prefix = "bulk-pdf" if pdf else "bulk"
                        source = f"{prefix}:{ident}{version}:{member_sha}"
                        with con:
                            result = index_text(
                                con, files, source=source, title=title, kind="paper", url=url,
                                revision=f"{version} sha256:{member_sha}".strip(),
                                license="Authorized local copy. Check version-specific rights.",
                                arxiv=ident,
                            )
                            con.execute("INSERT OR REPLACE INTO bulk_members VALUES(?,?,?,?,?,?,?,?)",
                                        (digest, i, name, ident, "indexed", "", source, result["sha256"]))
                        counts["indexed"] += 1
                        continue
                except (ValueError, EOFError, gzip.BadGzipFile, tarfile.TarError,
                        zlib.error, subprocess.SubprocessError) as e:
                    status, detail = "failed", str(e)[:300]
                # A mistaken mode selection cannot destroy a verified receipt.
                unchanged = (receipt and receipt["paper"] == ident and receipt["status"] == status
                             and receipt["detail"] == detail)
                if not unchanged and not (ident is None and receipt and receipt["status"] == "indexed"):
                    pending.append((digest, i, name, ident, status, detail))
                    if status == "failed" or len(pending) >= 512:
                        flush_misses()
                counts[status] += 1
                if status != "not_selected" and len(examples) < 20:
                    examples.append({"member": name, "status": status, "detail": detail})
        if signature_before != signature(os.fstat(raw.fileno())):
            raise ValueError("bulk archive changed during parsing")
        flush_misses()
    return {"archive_sha256": digest, "scanned_to_end": complete, "counts": dict(counts),
            "requested_not_seen": sorted(ident + version for ident, version in absent),
            "issues_sample": examples}
