"""Read a paper offline by arXiv ID, optional version and passage location."""
from __future__ import annotations

import re
import sqlite3
from urllib.parse import urlsplit

from .catalog import get_article, normalize_id
from .fts import _link, _overlaps, verified_version
from .report import claims


def reference(value: str) -> tuple[str, str, str]:
    """Parse arXiv IDs and canonical URLs as data. Never fetch the input URL."""
    value = value.strip()
    locator = ""
    if "://" in value:
        u = urlsplit(value)
        if u.scheme not in {"http", "https"} or u.netloc.lower() not in {"arxiv.org", "www.arxiv.org"}:
            raise ValueError("expected an arXiv URL or identifier")
        area, _, value = u.path.removeprefix("/").partition("/")
        if area not in {"abs", "pdf", "html"}:
            raise ValueError("expected an arXiv abstract, HTML or PDF URL")
        if area == "pdf":
            value = value.removesuffix(".pdf")
            if re.fullmatch(r"page=[1-9]\d*", u.fragment):
                locator = "p" + u.fragment[5:]
        elif area == "html" and u.fragment:
            locator = "#" + u.fragment
    ident, version = normalize_id(value)
    return ident, version, locator


def read(con: sqlite3.Connection, paper: str, *, source: str | None = None,
         path: str | None = None, fmt: str | None = None, locator: str | None = None,
         contains: str | None = None, limit: int = 3, offset: int = 0) -> dict:
    """Read passages, never silently substituting another revision of an article."""
    if limit < 1 or offset < 0:
        raise ValueError("use a positive limit and a nonnegative offset")
    ident, version, fragment = reference(paper)
    arxiv_file = False
    if fragment and locator and fragment != locator:
        raise ValueError("URL fragment and requested locator disagree")
    if "://" in paper:
        kind = urlsplit(paper.strip()).path.lstrip("/").split("/")[0]
        if kind in {"html", "pdf"}:
            arxiv_file = True
            if fmt and fmt != kind:
                raise ValueError("URL format and requested format disagree")
            fmt = kind
    locator = locator or fragment or None
    metadata = get_article(con, ident)
    versions, files, matches = {}, [], []
    ledger = claims()
    for row in con.execute("""
        SELECT d.paper AS id, d.source, d.revision, d.url AS file_url,
               d.license, d.sha256 AS edition_sha256, f.path, f.format, f.sha256
        FROM documents d JOIN files f USING(source)
        WHERE d.paper=? ORDER BY d.source, f.path""", (ident,)):
        item = dict(row)
        item["version"] = verified_version(item, versions) or None
        published = item["source"].startswith("journal/")
        if published:
            item["edition_kind"] = "journal"
            item["doi"] = "10.1038/" + item["source"].split("/", 1)[1]
        # A trusted bulk receipt can pin a revision from a source member
        # name or a PDF stamp. A revision label by itself cannot.
        pdf_receipt = item["source"].startswith(f"bulk-pdf:{ident}v")
        if item["source"].startswith(f"bulk:{ident}v") or pdf_receipt:
            match = re.fullmatch(r"bulk(?:-pdf)?:[^:]+(v[1-9]\d*):([0-9a-f]{64})", item["source"])
            valid_file = not pdf_receipt or (
                match and item["format"] == "pdf" and item["sha256"] == match[2]
                and item["path"] == ident.replace("/", "") + match[1] + ".pdf")
            if valid_file and match and item["revision"] == f"{match[1]} sha256:{match[2]}" and con.execute(
                """SELECT 1 FROM bulk_members WHERE source=? AND document_sha256=?
                   AND paper=? AND status='indexed'""",
                (item["source"], item["edition_sha256"], ident)).fetchone():
                item["version"] = match[1]
                item["version_evidence"] = "dated_stamp" if pdf_receipt else "bulk_member_name"
        if item["source"].startswith("lab/"):
            published = not item["version"]
            from sources import labs
            if "lab_provenance" not in versions:
                versions["lab_provenance"] = {
                    (r["id"], r["sha256"]): (r["doi"] or None,
                                             "author_hosted" if labs.is_lab(r) else "curated")
                    for r in labs.read_manifest()}
            item["doi"], item["edition_kind"] = versions["lab_provenance"].get(
                (item["id"], item["sha256"]), (None, "linked_manuscript"))
        elif item["source"].startswith("archive/"):
            from sources import archives
            if "archive_formats" not in versions:
                versions["archive_formats"] = {
                    (r["id"], r["sha256"]): r["format"] for r in archives.read_manifest()}
            archive_fmt = versions["archive_formats"].get((ident, item["edition_sha256"]))
            item["edition_kind"] = {"tex": "archived_tex", "typ": "derived_typst",
                                    "pdf": "curated"}.get(archive_fmt, "linked_manuscript")
            item["version_evidence"] = "dated_stamp" if item["version"] else None
            published = not item["version"]
        elif item["source"].startswith("july/"):
            # A third-party source directory name alone cannot verify an arXiv revision.
            item["edition_kind"] = "archived_tex"
            item["version_evidence"] = None
            published = True
        elif item["source"].startswith("publisher/"):
            item["edition_kind"] = "publisher_source"
            item["version_evidence"] = "publisher_filename" if item["version"] else None
        elif item["source"].startswith("proof/"):
            item["edition_kind"] = "concatenated_tex"
            item["version_evidence"] = "archive_provenance" if item["version"] else None
        elif item["source"].startswith("preprint/") and item["format"] == "pdf":
            item["edition_kind"] = "versioned_arxiv" if item["version"] else "linked_manuscript"
            item["version_evidence"] = "dated_stamp" if item["version"] else None
            published = not item["version"]
        elif item["source"].startswith(("manybody/", "research/", "preprint/")):
            is_html = item["format"] == "html"
            item["edition_kind"] = "archived_html" if is_html else "extracted_pdf_text"
            item["version_evidence"] = (
                ("html_header" if is_html else "extracted_stamp") if item["version"] else None)
            # Unversioned third-party LaTeXML may differ from current arxiv.org HTML.
            published = not item["version"]
        elif not published:
            item["edition_kind"] = "versioned_arxiv" if item["version"] else "linked_manuscript"
        item["selected"] = (
            (not version or item["version"] == version)
            and not (arxiv_file and published)
            and (not source or source == item["source"])
            and (not path or path == item["path"])
            and (not fmt or fmt == item["format"])
        )
        files.append(item)
        if item["selected"]:
            matches.append(item)
    passages, skipped = [], 0
    # Row order within a file is the order in which the parser emitted its
    # passages. Sorting by page or line strings would put p10 before p2.
    for doc in matches:
        sql = "SELECT locator,kind,content FROM passages WHERE source=? AND path=?"
        params = [doc["source"], doc["path"]]
        if locator:
            sql += " AND locator=?"
            params.append(locator)
        if contains:
            con.create_function("has_text", 1, lambda body: contains.casefold() in body.casefold())
            sql += " AND has_text(content)"
        for row in con.execute(sql + " ORDER BY rowid", params):
            if skipped < offset:
                skipped += 1
                continue
            item = {**doc, **dict(row)}
            item["url"] = _link(item, versions)
            item["overlapping_claims"] = [c["id"] for c in ledger if _overlaps(item, c)]
            item["citations"] = [r[0] for r in con.execute(
                "SELECT paper FROM citations WHERE source=? AND path=? AND locator=? ORDER BY paper",
                (doc["source"], doc["path"], item["locator"]))]
            passages.append(item)
            if len(passages) > limit:
                break
        if len(passages) > limit:
            break
    status = ("metadata_only" if not files else
              "version_unavailable" if version and not any(f["version"] == version for f in files)
              else "no_matching_file" if not matches else "no_matching_passage" if not passages
              else "available")
    return dict(id=ident, requested_version=version or None, title=metadata["title"],
                metadata_version=metadata["version"] or None, metadata_observed=metadata["observed"],
                metadata_deleted=bool(metadata["deleted"]), metadata_abstract=metadata.get("abstract", ""),
                article=f"https://arxiv.org/abs/{ident}{version}", status=status, files=files,
                passages=passages[:limit], next_offset=offset + limit if len(passages) > limit else None)
