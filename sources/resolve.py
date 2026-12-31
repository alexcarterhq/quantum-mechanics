"""Locate one catalogued paper without checking out a complete repository."""
from __future__ import annotations

import hashlib
import os
import re
import sqlite3
import tempfile
import urllib.request
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from urllib.parse import quote

from literature import catalog, documents
from . import (archives, collections, journal, july, labs, manuscripts, manybody, pinned_pdf, preprints, proofs,
               publisher, reformatted, rendered, research, stamped)


def _format(filename: str) -> str:
    ext = Path(filename).suffix[1:].lower()
    return {"bbl": "bib", "txt": "tex", "typ": "txt"}.get(ext, ext)


@dataclass(frozen=True)
class Edition:
    source: str
    repo: str
    revision: str
    path: str
    rights: str
    parts: list[dict]
    encodings: dict | None = None
    title: str | None = None
    package: dict | None = None
    archive: dict | None = None
    proof: dict | None = None
    july: dict | None = None

    def location(self, item: dict) -> str:
        root = PurePosixPath(self.path)
        rel = root if root.name == item["file"] else root / item["file"]
        if (rel.is_absolute() or ".." in rel.parts or str(rel) in {"", "."}
                or not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", self.repo)
                or not re.fullmatch("[a-f0-9]{40}", self.revision)):
            raise ValueError("invalid pinned file location")
        return str(rel)

    @property
    def url(self) -> str:
        if self.proof:
            return proofs.url(self.proof)
        if self.archive:
            return archives.url(self.archive)
        if self.package:
            return publisher.URL + "/" + self.package["file"]
        if self.source.startswith(labs.KEY):
            return labs.url(self.parts[0])
        kind = "blob" if self.path == self.location(self.parts[0]) else "tree"
        return f"https://github.com/{self.repo}/{kind}/{self.revision}/{quote(self.path)}"

    def _format(self, row: dict) -> str:
        # Older manuscripts can store TeX in a .txt file. These archives
        # use that suffix for plain text extracted from a PDF.
        if self.source.startswith((manybody.KEY, research.KEY, preprints.KEY)):
            return Path(row["file"]).suffix[1:]
        return _format(row["file"])

    def summarize(self) -> dict:
        return dict(source=self.source, url=self.url, rights=self.rights,
                    files=len(self.parts), bytes=sum(int(r["bytes"]) for r in self.parts),
                    formats=sorted({self._format(r) for r in self.parts}),
                    versions=sorted({r["version"] for r in self.parts if r.get("version")}),
                    sha256=rendered.edition(self.parts))

    def matches(self, version: str, fmt: str | None) -> bool:
        # Each version must belong to the requested format in this exact file.
        return any((not version or version == row.get("version")) and
                   (not fmt or self._format(row) == fmt) for row in self.parts)

    def _read(self, cache: Path, part: dict, offline: bool) -> bytes:
        name = self.location(part)
        own = cache / "lookup" / self.revision / name
        checkout = cache / "reading" / self.repo.split("/")[1] / name
        amount = int(part["bytes"])
        if not 0 <= amount <= documents.MAX_TEXT_BYTES:
            raise ValueError("invalid pinned size")
        for path in (own, checkout):
            if path.is_symlink():
                raise ValueError("unexpected symlink in article cache")
            if path.is_file():
                if path.stat().st_size != amount:
                    raise ValueError(f"unexpected size for {path}")
                data = path.read_bytes()
                break
        else:
            if offline:
                raise FileNotFoundError(f"uncached article file {name}")
            url = f"https://raw.githubusercontent.com/{self.repo}/{self.revision}/{quote(name)}"
            with urllib.request.build_opener(pinned_pdf._NoRedirect()).open(url, timeout=60) as resp:
                data = resp.read(amount + 1)
        if len(data) != amount or hashlib.sha256(data).hexdigest() != part["sha256"]:
            raise ValueError(f"article size or SHA-256 mismatch in {name}")
        if not own.exists() and not checkout.exists():
            own.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=own.parent) as tmp:
                saved = Path(tmp) / "verified"
                saved.write_bytes(data)
                os.link(saved, own)
        return data

    def parse(self, con: sqlite3.Connection, cache: Path, ident: str, offline: bool) -> None:
        for family, folder in ((manybody, "manybody"), (research, "research"), (preprints, "preprints")):
            if not self.source.startswith(family.KEY):
                continue
            row, = self.parts
            if self.source != family.KEY + ident or row["id"] != ident:
                raise ValueError("rendering source and paper ID disagree")
            family.add(con, cache / folder, row, fetch=not offline)
            return
        if self.proof:
            if self.proof["id"] != ident or self.source != proofs.KEY + ident:
                raise ValueError("proof source and paper ID disagree")
            proofs.add(con, cache / "proofs", self.proof, fetch=not offline)
            return
        if self.july:
            if self.july["id"] != ident or self.source != july.KEY + ident:
                raise ValueError("July source and paper ID disagree")
            july.add(con, cache / "july", self.july, fetch=not offline)
            return
        if self.archive:
            archives.add(con, cache / "archives", self.archive, fetch=not offline)
            return
        if self.package:
            publisher.add(con, cache / "publisher", self.package, fetch=not offline)
            return
        if self.source.startswith(labs.KEY):
            labs.add(con, cache / "labs", self.parts[0], fetch=not offline)
            return
        if self.source.startswith(collections.KEY):
            collections.add(con, cache / "reading" / "collections", self.parts[0], fetch=not offline)
            return
        if self.source.startswith(journal.KEY):
            journal.add(con, cache / "journal", self.parts[0], fetch=not offline)
            return
        files = ((r["file"], Path(r["file"]).suffix[1:].lower(), self._read(cache, r, offline))
                 for r in self.parts)
        with con:
            result = documents.index_text(con, files, source=self.source,
                                          title=self.title or catalog.get_article(con, ident)["title"],
                                          kind="paper", url=self.url, revision=self.revision,
                                          license=self.rights, arxiv=ident, encodings=self.encodings)
            if result["sha256"] != rendered.edition(self.parts):
                raise ValueError(f"incomplete article {self.source}")


def editions(ident: str) -> list[Edition]:
    ident = catalog.normalize_id(ident)[0]
    options = []
    # Keep article-level parsing consistent with the corpus even when an edition
    # contains both an HTML rendering and a PDF from different versions.
    if rows := rendered.read_manifest().get(ident):
        root = rendered.ROOT
        options.append(Edition(rendered.KEY + ident, root["repo"], root["revision"],
                               root["root"], rendered.RIGHTS, rows))
    for row in stamped.read_manifest():
        if row["id"] != ident:
            continue
        folder = row["folder"]
        parts = [dict(row, file=folder + ".pdf", version=row["version"]
                      if row["identity"] == "stamp" else "")]
        root = reformatted.ROOT
        options.append(Edition(stamped.KEY + folder, root["repo"], root["revision"], folder,
                               "Public research copy. Rights remain with the source. No republication.",
                               parts))
    for row in collections.read_manifest():
        if row["id"] == ident:
            repo, rev = collections.repository(row["file"])
            options.append(Edition(collections.KEY + ident, repo, rev, row["file"],
                                   collections.RIGHTS, [row]))
    texts = [e for e in manuscripts.editions().values() if e["arxiv"] == ident]
    if texts:
        parts = manuscripts.read_manifest()
        for item in texts:
            key = item["source"]
            pieces = [dict(p, version=item.get("version", "")) for p in parts[key]]
            options.append(Edition(key, item["repo"], item["revision"], item["root"],
                                   item["license"], pieces, item.get("encodings"), item.get("title"),
                                   item.get("package"), proof=item.get("proof"), july=item.get("july")))
    for row in labs.read_manifest():
        if row["id"] == ident:
            options.append(Edition(labs.KEY + ident, *labs.PINS[row["repo"]], row["path"],
                                   labs.rights(row), [row]))
    for row in archives.read_manifest():
        if row["id"] == ident:
            parts = [dict(item, version=row["version"]) for item in row["files"]]
            base = parts[0]["path"]
            if row["format"] != "pdf":
                base = base.removesuffix(parts[0]["file"]).rstrip("/")
            options.append(Edition(archives.KEY + ident, *archives.PINS[row["repo"]], base,
                                   archives.rights(row), parts, archive=row))
    for row in manybody.read_manifest():
        if row["id"] == ident:
            options.append(Edition(manybody.KEY + ident, manybody.REPO, manybody.REVISION,
                                   "sources/" + row["file"], manybody.rights(row), [row]))
    for family in (research, preprints):
        for row in family.read_manifest():
            if row["id"] == ident:
                options.append(Edition(family.KEY + ident, *family.PINS[row["repo"]],
                                       family.path(row), family.rights(row), [row]))
    for row in journal.read_manifest():
        if row["id"] == ident:
            options.append(Edition(journal.KEY + row["file"][:-4], *journal.PINS[row["repo"]],
                                   row["file"], journal.RIGHTS, [row]))
    return sorted(options, key=lambda e: (e.source.startswith(journal.KEY),
                                         not any(r.get("version") for r in e.parts)))
