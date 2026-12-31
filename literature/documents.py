"""Read local scholarly material. TeX is treated strictly as text, never executed."""

from __future__ import annotations

import hashlib
import json
import re
import sqlite3
import subprocess
from collections.abc import Iterator
from pathlib import Path

from . import gutenberg
from .catalog import ARXIV, normalize_id
from .cnxml import cnxml_blocks
from .latexml import html_blocks
from .rst import rst_blocks

TYPES = {".tex": "tex", ".md": "md", ".markdown": "md", ".txt": "txt", ".pdf": "pdf",
         ".bib": "bib", ".html": "html", ".cnxml": "cnxml", ".rst": "rst"}
TEXT_KIND = re.compile(
    r"^\s*(?:\*{0,2}|#{1,6}\s+)(theorem|lemma|corollary|proposition|definition|postulate|"
    r"axiom|proof|example|exercise)\b", re.I
)
TEX_KIND = re.compile(
    r"\\begin\s*\{(theorem|thm|lemma|corollary|proposition|definition|postulate|axiom|"
    r"proof|example|exercise|equation|align|gather|multline)\*?\}", re.I
)
HEADER = re.compile(r"^\s*(?:#{1,6}\s+|\\(?:chapter|(?:sub)*section|part|paragraph)\*?\s*[{[])")
ARXIV_CITATION = re.compile(
    r"(?:arxiv\s*:\s*|arxiv\.org/(?:abs|pdf|html)/|(?:eprint|arxivid)\s*=\s*[{\"]\s*)"
    + ARXIV.pattern + r"(?![\w])", re.I
)
LEGACY_SUBJECT = re.compile(r"([a-z]+(?:-[a-z]+)?)\.[a-z]+(?:-[a-z]+)?/(\d{7})", re.I)
TEX_COMMENTS = re.compile(r"(?<!\\)%.*$")
MAX_TEXT_BYTES = 100 * 1024 * 1024
# A PDF-to-text dump may encode equation glyphs as nonprinting controls.
# Preserve LF and CRLF boundaries, even when the dump embeds form feeds.
EXTRACTED_GLYPHS = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u2028\u2029]|\r(?!\n)")


def citation_id(con: sqlite3.Connection, raw: str) -> str:
    """Resolve an archive.subject legacy spelling only with matching catalog evidence."""
    match = LEGACY_SUBJECT.fullmatch(raw)
    if not match:
        return raw
    if con.execute("SELECT 1 FROM papers WHERE id=?", (raw,)).fetchone():
        return raw
    candidate = match[1].lower() + "/" + match[2]
    row = con.execute("SELECT categories FROM papers WHERE id=? AND deleted=0", (candidate,)).fetchone()
    if row and raw.partition("/")[0].lower() in row[0].lower().split():
        return candidate
    return raw


def normalize_citations(con: sqlite3.Connection) -> dict:
    """Revisit legacy aliases after importing metadata. Only citation edges change."""
    aliases = {}
    seen = inserted = 0
    with con:
        if not con.in_transaction:
            con.execute("BEGIN IMMEDIATE")
        candidates = con.execute(
            "SELECT DISTINCT paper FROM citations WHERE paper GLOB '*.*/*' ORDER BY paper"
        ).fetchall()
        for (raw,) in candidates:
            ident = citation_id(con, raw)
            if ident == raw:
                continue
            aliases[raw] = ident
            # Match the direct parser's duplicate and self-citation handling.
            inserted += con.execute(
                """INSERT OR IGNORE INTO citations(source,path,locator,paper)
                   SELECT c.source,c.path,c.locator,? FROM citations c JOIN documents d USING(source)
                   WHERE c.paper=? AND d.paper IS NOT ?""", (ident, raw, ident),
            ).rowcount
            seen += con.execute("DELETE FROM citations WHERE paper=?", (raw,)).rowcount
    return {"resolved_ids": len(aliases), "mentions": seen, "new_edges": inserted,
            "coalesced_or_self": seen - inserted, "aliases": aliases}


def paths(root: Path, fmt: str) -> list[tuple[str, Path, str]]:
    if root.is_symlink():
        raise ValueError("source may not be a symbolic link")
    if not root.exists():
        raise FileNotFoundError(root)
    folder = root.is_dir()
    items = sorted(root.rglob("*")) if folder else [root]
    found = []
    for path in items:
        relative = path.relative_to(root) if folder else Path(path.name)
        if any(p.startswith(".") for p in relative.parts) or path.is_symlink() or not path.is_file():
            continue
        suffix = path.suffix.lower()
        # A Gutenberg HTML edition needs physical lines and image-embedded
        # TeX. Never route an arbitrary .htm file through this book reader.
        kind = "gutenberg" if fmt == "gutenberg" and suffix in {".htm", ".tex"} else TYPES.get(suffix)
        if kind is None or (fmt not in {"auto", kind} and not (fmt == "tex" and kind == "bib")):
            continue
        if fmt == "auto" and folder and kind == "pdf" and path.with_suffix(".tex").exists():
            continue
        found.append((relative.as_posix(), path, kind))
    if not found:
        raise ValueError(f"no matching source files at {root}")
    return found


def classify(line: str) -> str | None:
    if match := TEX_KIND.search(line):
        tag = match.group(1).lower()
        if tag in {"align", "gather", "multline"}:
            return "equation"
        return "theorem" if tag == "thm" else tag
    if match := TEXT_KIND.match(line):
        return match.group(1).lower()
    if HEADER.match(line):
        return "heading"
    if line.lstrip().startswith((r"\[", "$$")):
        return "equation"
    if line.lstrip().startswith((r"\bibitem", "@")):
        return "reference"
    return None


def blocks(text: str, kind: str) -> Iterator[tuple[str, str, str]]:
    """Partition source text into citable spans. Classification is heuristic."""
    if kind == "gutenberg":
        if re.match(r"\s*<!DOCTYPE html>", text, re.I):
            yield from gutenberg.html_blocks(text)
            return
        text = gutenberg.tex_body(text)
    if kind in {"html", "cnxml", "rst"}:
        yield from {"html": html_blocks, "cnxml": cnxml_blocks, "rst": rst_blocks}[kind](text)
        return
    if kind == "pdf":
        for n, page in enumerate(text.split("\f"), 1):
            if page.strip():
                yield f"p{n}", "page", page.strip()
        return
    lines: list[str] = []
    start, tag = 1, "text"
    for n, raw in enumerate(text.splitlines() + [""], 1):
        # Gutenberg transcribers put correction notices inside displayed
        # equations. Keep those source lines together with the printed label.
        line = TEX_COMMENTS.sub("", raw) if kind in {"tex", "bib"} else raw
        current = classify(line)
        if kind == "gutenberg":
            if gutenberg.HEADER.match(line):
                current = "heading"
            elif gutenberg.MARKER.match(line):
                current = "notice"
        if lines and (current or not line.strip() or len(lines) >= 80):
            yield f"L{start}-L{n - 1}", tag, "\n".join(lines).strip()
            lines = []
        if line.strip():
            if not lines:
                start, tag = n, current or "text"
            lines.append(line)
            if kind == "gutenberg" and tag == "equation" and gutenberg.DISPLAY_END.match(line):
                yield f"L{start}-L{n}", tag, "\n".join(lines).strip()
                lines = []


def decode(data: bytes, kind: str, name: str) -> tuple[str, str]:
    digest = hashlib.sha256(data).hexdigest()
    if kind == "gutenberg":
        return digest, gutenberg.decode(data)
    if kind == "pdf":
        # Use a single copy of the input for both the content hash and Poppler.
        result = subprocess.run(
            ["pdftotext", "-layout", "-enc", "UTF-8", "-", "-"],
            input=data, capture_output=True, timeout=120,
        )
        if result.returncode:
            raise ValueError("pdftotext failed: " + result.stderr.decode("utf-8", "replace")[:300])
        data = result.stdout
        if not data.strip():
            raise ValueError(f"no PDF text in {name}, OCR or a source edition is required")
    # Some archived JabRef bibliographies explicitly declare Windows encoding.
    if kind == "bib" and re.search(br"(?im)^%\s*encoding:\s*(?:windows-|cp)1252\b", data[:500]):
        return digest, data.decode("cp1252")
    try:
        return digest, data.decode("utf-8-sig")
    except UnicodeDecodeError:
        # Some older TeX submissions specify their 8-bit encoding explicitly.
        encoding = re.search(
            rb"(?im)^\s*\\usepackage\s*\[\s*(latin1|latin9|ansinew|cp1252)\s*\]\s*\{inputenc\}",
            data[:8192],
        )
        if kind != "tex" or not encoding:
            raise
        codec = {b"latin1": "iso8859-1", b"latin9": "iso8859-15"}.get(encoding[1].lower(), "cp1252")
        return digest, data.decode(codec)


def local_files(root: Path, fmt: str) -> Iterator[tuple[str, str, bytes]]:
    for name, path, kind in paths(root, fmt):
        limit = gutenberg.LIMIT if kind == "gutenberg" else MAX_TEXT_BYTES
        if path.stat().st_size > limit:
            raise ValueError(f"file exceeds {limit} bytes: {path}")
        yield name, kind, path.read_bytes()


def parse(con: sqlite3.Connection, root: Path, *, source: str, title: str, kind: str,
          url: str, revision: str, license: str, fmt: str = "auto",
          arxiv: str | None = None, expected_sha256: str | None = None) -> dict:
    """Replace the local rendering of a source atomically when all files have parsed."""
    with con:
        result = index_text(con, local_files(root, fmt), source=source, title=title, kind=kind,
                            url=url, revision=revision, license=license, arxiv=arxiv)
        if expected_sha256 is not None and result["sha256"] != expected_sha256:
            raise ValueError(f"document SHA-256 mismatch for {source}")
        return result


def index_text(con: sqlite3.Connection, files: Iterator[tuple[str, str, bytes]], *,
               source: str, title: str, kind: str, url: str, revision: str,
               license: str, arxiv: str | None, encodings: dict[str, str] | None = None,
               extracted_glyphs: int | None = None) -> dict:
    """Write one document under the caller's transaction, from local or archived bytes."""
    if not re.fullmatch(r"[-a-zA-Z0-9_./:]+", source):
        raise ValueError("use a space-free source key")
    if not all(s.strip() for s in (title, url, revision, license)):
        raise ValueError("title, URL, revision and rights labels are required")
    if not arxiv and source.lower().startswith("arxiv:"):
        arxiv = source.split(":", 1)[1]
    paper = normalize_id(arxiv)[0] if arxiv else None
    if paper and kind != "paper":
        raise ValueError("only a paper may have an arXiv identifier")
    full_hash = hashlib.sha256()
    blocks_read = cited = count = 0
    con.execute("DELETE FROM documents WHERE source=?", (source,))
    con.execute("INSERT INTO documents VALUES(?,?,?,?,?,?,?,?)",
                (source, title, kind, url, revision, license, paper, ""))
    for name, file_type, data in files:
        count += 1
        if encodings and name in encodings:
            if file_type not in {"tex", "bib"} or encodings[name] not in {
                    "cp932", "mac_roman", "cp1252", "latin1"}:
                raise ValueError(f"unsupported encoding override in {name}")
            digest = hashlib.sha256(data).hexdigest()
            text = data.decode(encodings[name])
        else:
            digest, text = decode(data, file_type, name)
        if extracted_glyphs is not None:
            # Opt-in for a single extracted text file. Both hashes still use the raw bytes.
            if file_type != "txt" or count != 1:
                raise ValueError("expected one text extraction")
            text, found = EXTRACTED_GLYPHS.subn("\ufffd", text)
            if found != extracted_glyphs:
                raise ValueError("unexpected count of nonprinting glyphs")
        full_hash.update(json.dumps([name, digest], ensure_ascii=False).encode() + b"\n")
        con.execute("INSERT INTO files VALUES (?,?,?,?)", (source, name, file_type, digest))
        for locator, tag, passage in blocks(text, file_type):
            blocks_read += 1
            con.execute("INSERT INTO passages VALUES (?,?,?,?,?)",
                        (source, name, locator, tag, passage))
            refs = {citation_id(con, match["id"]) for match in ARXIV_CITATION.finditer(passage)}
            refs.discard(paper)
            con.executemany("INSERT INTO citations VALUES (?,?,?,?)",
                            ((source, name, locator, ref) for ref in sorted(refs)))
            cited += len(refs)
    if not blocks_read:
        raise ValueError("no readable text was extracted")
    con.execute("UPDATE documents SET sha256=? WHERE source=?", (full_hash.hexdigest(), source))
    return {"source": source, "files": count, "passages": blocks_read,
            "citation_mentions": cited, "sha256": full_hash.hexdigest()}
