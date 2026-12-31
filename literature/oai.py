"""Serial OAI-PMH synchronization for arXivRaw, with bounded retries and restart."""

from __future__ import annotations

import gzip
import hashlib
import http.client
import os
import re
import sqlite3
import time
import urllib.parse
import urllib.request
from datetime import date, datetime, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from xml.etree import ElementTree as ET

from .catalog import store_batch

BASE = "https://oaipmh.arxiv.org/oai"
N = {"o": "http://www.openarchives.org/OAI/2.0/", "a": "http://arxiv.org/OAI/arXivRaw/"}


class ExpiredToken(ValueError):
    pass


def read_page(data: bytes) -> tuple[str, list[dict], str, str]:
    if b"<!DOCTYPE" in data.upper() or b"\x00" in data:
        raise ValueError("OAI XML must not declare a DTD")
    try:
        root = ET.fromstring(data)
    except ET.ParseError as e:
        raise ValueError(f"bad OAI XML: {e}") from e
    response = root.findtext("o:responseDate", namespaces=N)
    if not response:
        raise ValueError("missing OAI response timestamp")
    datetime.fromisoformat(response)
    error = root.find("o:error", N)
    if error is not None:
        code = error.get("code")
        if code == "badResumptionToken":
            raise ExpiredToken(error.text)
        if code == "noRecordsMatch":
            return response, [], "", ""
        raise ValueError(f"OAI error {code}: {error.text}")
    listing = root.find("o:ListRecords", N)
    if listing is None:
        raise ValueError("missing ListRecords")
    records = []
    stamp = ""
    for row in listing.findall("o:record", N):
        head = row.find("o:header", N)
        if head is None:
            raise ValueError("missing OAI record header")
        key = head.findtext("o:identifier", "", N).removeprefix("oai:arXiv.org:")
        modified = head.findtext("o:datestamp", "", N)[:10]
        date.fromisoformat(modified)
        stamp = max(stamp, modified)
        if head.get("status") == "deleted":
            records.append({"id": key, "deleted": True})
            continue
        raw = row.find("o:metadata/a:arXivRaw", N)
        if raw is None or raw.findtext("a:id", "", N) != key:
            raise ValueError(f"metadata does not match identifier {key}")
        record = {k: raw.findtext(f"a:{k}", "", N)
                  for k in ("id", "title", "abstract", "authors", "categories", "license", "doi")}
        record["versions"] = []
        for version in raw.findall("a:version", N):
            entry = {"version": version.attrib["version"],
                     "created": version.findtext("a:date", "", N)}
            for field in ("size", "source_type"):
                if value := version.findtext(f"a:{field}", "", N):
                    entry[field] = value
            record["versions"].append(entry)
        record["update_date"] = modified
        records.append(record)
    token = listing.findtext("o:resumptionToken", "", N).strip()
    if not records:
        raise ValueError("empty ListRecords without noRecordsMatch")
    return response, records, token, stamp


def retry_seconds(header: str) -> float:
    if header.isdigit():
        return int(header)
    if header:
        try:
            return max(0, (parsedate_to_datetime(header) - datetime.now(timezone.utc)).total_seconds())
        except (TypeError, ValueError):
            pass
    return 0


def fetch(url: str) -> bytes:
    request = urllib.request.Request(url, headers={"User-Agent": "QM-Lean-Literature/1.0"})
    for attempt in range(5):
        # Include the first request so two consecutive CLI invocations stay spaced.
        time.sleep(3)
        try:
            with urllib.request.urlopen(request, timeout=120) as result:
                content = result.read(64 * 1024**2 + 1)
                if len(content) > 64 * 1024**2:
                    raise ValueError("OAI response exceeds 64 MiB")
                return content
        except (OSError, http.client.HTTPException) as error:
            code = getattr(error, "code", None)
            if attempt == 4 or code not in {None, 429, 500, 502, 503, 504}:
                raise
            if code is None and "403" in str(error):
                raise
            retry = (getattr(error, "headers", None) or {}).get("Retry-After", "")
            time.sleep(max(2 ** (attempt + 1), retry_seconds(retry)))
    raise AssertionError("retry loop must return or raise")


def harvest(con: sqlite3.Connection, name: str, start: str | None = None,
            pages: int | None = None, *, getter=fetch) -> dict:
    """Synchronize one run. The input date is a modification watermark, not publication time."""
    if not re.fullmatch(r"[\w-]+", name) or (pages is not None and pages <= 0):
        raise ValueError("use a simple harvest name and a positive page bound")
    if start:
        start = date.fromisoformat(start).isoformat()
    db = Path(con.execute("PRAGMA database_list").fetchone()["file"])
    root = db.parent / "oai" / name
    root.mkdir(parents=True, exist_ok=True)
    with con:
        con.execute("INSERT OR IGNORE INTO harvests VALUES (?,?,NULL,NULL,0,0,NULL)",
                    (name, start or ""))
    state = dict(con.execute("SELECT * FROM harvests WHERE name=?", (name,)).fetchone())
    if start and state["started"] != start:
        raise ValueError("this harvest already has a different start date")
    retrieved, restarted = 0, False
    while not state["complete"] and (pages is None or retrieved < pages):
        params = {"verb": "ListRecords"}
        if state["token"]:
            params["resumptionToken"] = state["token"]
        else:
            params["metadataPrefix"] = "arXivRaw"
            if day := state["datestamp"] or state["started"]:
                params["from"] = day
        url = BASE + "?" + urllib.parse.urlencode(params)
        raw = getter(url)
        try:
            response, rows, token, day = read_page(raw)
        except ExpiredToken:
            if not state["token"] or restarted:
                raise
            # Datestamps are whole days. Replay the entire boundary day.
            state["token"] = ""
            restarted = True
            continue
        if token and token == state["token"]:
            raise ValueError("repeated OAI continuation token")
        digest = hashlib.sha256(raw).hexdigest()
        dest = root / (digest + ".xml.gz")
        if not dest.exists():
            part = dest.with_suffix(f".{os.getpid()}.part")
            part.write_bytes(gzip.compress(raw, compresslevel=3, mtime=0))
            part.replace(dest)
        with con:
            store_batch(con, f"oai/{name}", url, response[:10], digest, iter(rows))
            state.update(token=token, datestamp=max(state["datestamp"] or "", day),
                         complete=int(not token), pages=state["pages"] + 1, last_response=response)
            con.execute("""UPDATE harvests SET token=:token,datestamp=:datestamp,complete=:complete,
                           pages=:pages,last_response=:last_response WHERE name=:name""", state)
        retrieved += 1
        restarted = False
    return {key: state[key] for key in ("name", "datestamp", "pages", "complete", "last_response")}
