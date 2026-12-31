"""Read one arXiv PDF, checking its dated first-page stamp before using it.

Keep this opt-in path separate from the pinned editions. A stamp is evidence
of article identity and revision. It does not authenticate the bytes of an
untrusted local file. Supply an independent digest to check those bytes.
"""
from __future__ import annotations

import hashlib
import re
import sqlite3
import subprocess
import urllib.request
from datetime import date
from pathlib import Path

from . import catalog, documents, reading
from sources.stamped import STAMP

MONTHS = "jan feb mar apr may jun jul aug sep oct nov dec".split()


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise ValueError("unexpected redirect for arXiv PDF")


def address(ident: str, version: str) -> str:
    if (catalog.normalize_id(ident + version) != (ident, version)
            or ".." in ident or not ident[0].isalnum()):
        raise ValueError("expected a canonical arXiv identifier")
    return "https://arxiv.org/pdf/" + ident + version


def read_bytes(ident: str, version: str, path: Path | None, expected: str | None) -> bytes:
    """One bounded read. A URL supplied as an identifier is never dereferenced."""
    if expected is not None and not re.fullmatch("[a-fA-F0-9]{64}", expected):
        raise ValueError("expected a 64-digit SHA-256")
    if path is not None:
        if not path.is_file():
            raise ValueError("expected a local PDF file")
        stream = path.open("rb")
    else:
        request = urllib.request.Request(address(ident, version), headers={
            "Accept": "application/pdf", "User-Agent": "QuantumMechanics-Reader/0.1"})
        stream = urllib.request.build_opener(_NoRedirect()).open(request, timeout=90)
    with stream:
        data = stream.read(documents.MAX_TEXT_BYTES + 1)
    if len(data) > documents.MAX_TEXT_BYTES:
        raise ValueError("PDF exceeds the size limit")
    if expected and hashlib.sha256(data).hexdigest() != expected.lower():
        raise ValueError("PDF SHA-256 mismatch")
    return data


def first_page(data: bytes) -> str:
    """Extract page one once for stamp and optional bibliographic checks."""
    if not data.startswith(b"%PDF-") or len(data) > documents.MAX_TEXT_BYTES:
        raise ValueError("invalid PDF signature or size")
    result = subprocess.run(["pdftotext", "-f", "1", "-l", "1", "-enc", "UTF-8", "-", "-"],
                            input=data, capture_output=True, timeout=120)
    if result.returncode:
        raise ValueError("cannot extract the PDF first page")
    return result.stdout.decode("utf-8")


def check_first_page(page: str, ident: str, version: str = "") -> str:
    """Refuse missing, ambiguous and contradictory revision stamps."""
    stamps = set()
    for stamp in STAMP.finditer(page):
        printed = re.search(r"(\d{1,2})\s*([a-z]{3})\s*((?:19|20)\d{2})$", stamp[0], re.I)
        if printed is None:
            raise ValueError("missing arXiv date")
        try:
            day = date(int(printed[3]), MONTHS.index(printed[2].casefold()) + 1, int(printed[1]))
        except ValueError as err:
            raise ValueError("invalid arXiv date") from err
        stamps.add((*catalog.normalize_id(stamp[1]), day))
    if len(stamps) != 1:
        raise ValueError("expected a unique dated arXiv stamp on the first page")
    found, rev, _ = stamps.pop()
    if ident != found or (version and rev != version):
        raise ValueError(f"PDF stamp {found}{rev} disagrees with requested {ident}{version}")
    return rev


def check_stamp(data: bytes, ident: str, version: str = "") -> str:
    return check_first_page(first_page(data), ident, version)


def lookup(con: sqlite3.Connection, ident: str, version: str, title: str,
           path: Path | None, expected: str | None, **filters) -> dict:
    """The caller provides a private, single-record in-memory database."""
    data = read_bytes(ident, version, path, expected)
    actual = check_stamp(data, ident, version)
    digest = hashlib.sha256(data).hexdigest()
    origin = "local" if path is not None else "arxiv"
    url = address(ident, actual)
    key = f"{origin}-pdf:{ident}{actual}:{digest}"
    filename = ident.replace("/", "") + actual + ".pdf"
    with con:
        documents.index_text(con, iter([(filename, "pdf", data)]), source=key,
                             title=title, kind="paper", url=url, revision=f"{actual} sha256:{digest}",
                             license="Check the rights for this specific arXiv revision.", arxiv=ident)
    # The verified stamp above establishes the revision for this one file.
    # The general catalogue reader trusts only persistent, replayable evidence.
    page = reading.read(con, ident, source=key, fmt="pdf", **filters)
    for item in page["passages"]:
        item.update(version=actual, edition_kind="versioned_arxiv", version_evidence="dated_stamp")
    return dict(source=key, status=page["status"], passages=page["passages"],
                next_offset=page["next_offset"],
                pdf=dict(origin=origin, url=url, version=actual, bytes=len(data),
                         sha256=digest, checked_expected_digest=bool(expected)))
