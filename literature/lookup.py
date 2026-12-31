"""Read one arXiv record and optional verified text without importing the full archive."""

from __future__ import annotations

import sqlite3
from contextlib import closing
from pathlib import Path
from urllib.parse import urlsplit

from . import catalog, reading, shards, snapshot
from sources import resolve


def load_record(con: sqlite3.Connection, file: snapshot.File, ident: str, offline: bool) -> dict:
    """Verify the full backing file, retaining only the requested row in memory."""
    file.fetch(offline)
    records = (catalog.geiger_rows if file.mirror == "geiger" else catalog.json_rows)(file.path)
    with closing(records):
        record = next((r for r in records if r and catalog.normalize_id(r["id"])[0] == ident), None)
    if not record:
        raise ValueError(f"identifier {ident} absent from {file.name}")
    with con:
        catalog.store_batch(con, file.mirror, file.url, snapshot.OBSERVED[file.mirror],
                            file.checksum, iter([record]))
    return catalog.get_article(con, ident)


def lookup(paper: str, *, offline: bool = False, text: bool = False,
           plan: bool = False, source: str | None = None, fmt: str | None = None,
           locator: str | None = None, contains: str | None = None,
           offset: int = 0, limit: int = 1, arxiv_pdf: bool = False,
           local_pdf: Path | None = None, sha256: str | None = None) -> dict:
    ident, version, fragment = reading.reference(paper)
    file = shards.load().file(ident)
    if limit < 1 or offset < 0:
        raise ValueError("use a positive limit and a nonnegative offset")
    if fragment and locator and fragment != locator:
        raise ValueError("URL fragment and requested locator disagree")
    kind = urlsplit(paper.strip()).path.lstrip("/").split("/")[0] if "://" in paper else ""
    if kind in {"html", "pdf"}:
        if fmt and fmt != kind:
            raise ValueError("URL format and requested format disagree")
        fmt = kind
    direct = arxiv_pdf or local_pdf is not None
    if arxiv_pdf and (offline or local_pdf is not None):
        raise ValueError("an arXiv request conflicts with offline or local PDF mode")
    if direct and (source or fmt not in {None, "pdf"} or plan):
        raise ValueError("a direct PDF cannot be combined with a source, other format or plan")
    if sha256 is not None and not direct:
        raise ValueError("use --sha256 only with a direct or local PDF")
    available = resolve.editions(ident)
    matching = [e for e in available if e.matches(version, fmt)
                and (not source or source == e.source)
                and not (kind in {"html", "pdf"}
                         and e.source.startswith(("journal/", "lab/", "archive/", "research/"))
                         and not any(r.get("version") for r in e.parts))]
    result = dict(id=ident, requested_version=version or None, article=f"https://arxiv.org/abs/{ident}{version}",
                  metadata_file=dict(file=file.name, url=file.url, sha256=file.checksum,
                                     observed=snapshot.OBSERVED[file.mirror], bytes=file.size),
                  editions=[dict(e.summarize(), eligible=e in matching) for e in available])
    if plan:
        return result
    with closing(catalog.connect(Path(":memory:"))) as con:
        meta = load_record(con, file, ident, offline)
        result["metadata"] = {k: meta[k] for k in ("title", "authors", "categories", "abstract",
                                "version", "created", "updated", "doi", "license", "deleted") if k in meta}
        if direct:
            if meta["deleted"]:
                raise ValueError("the metadata marks this identifier inactive")
            from .arxiv_pdf import lookup as pdf_lookup
            result.update(pdf_lookup(con, ident, version, meta["title"], local_pdf, sha256,
                                     locator=locator or fragment or None, contains=contains,
                                     offset=offset, limit=limit))
            return result
        if not text:
            return result
        if not matching:
            status = ("metadata_only" if not available else
                      "version_unavailable" if version and not any(e.matches(version, None)
                                                                  for e in available)
                      else "no_matching_file")
            result.update(status=status, passages=[])
            return result
        if meta["deleted"]:
            raise ValueError("the metadata marks this identifier inactive")
        chosen = matching[0]
        chosen.parse(con, snapshot.CACHE, ident, offline)
        data = reading.read(con, paper, source=chosen.source, fmt=fmt, locator=locator,
                            contains=contains, offset=offset, limit=limit)
        result.update(source=chosen.source, status=data["status"], passages=data["passages"],
                      next_offset=data["next_offset"])
        return result
