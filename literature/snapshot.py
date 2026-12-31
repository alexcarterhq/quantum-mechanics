"""Acquire pinned, public metadata mirrors without running third-party code.

This module's command is only for rebuilding the file inventory. Normal replay
uses the reviewed hashes in metadata.tsv and does not need a local Git executable.
"""

from __future__ import annotations

import csv
import gzip
import hashlib
import http.client
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = HERE / ".cache"
MIRRORS = {
    "geiger": ("staeiou/arxiv_archive", "f043eb1d71da6ed2fb9eac63ab8707359ff606ea",
               "processed_data/20200101/per_category"),
    "arxivdb": ("guanqun-yang/ArxivDB", "8a6c32f9bbc74edbf770ac2bcbecd1c1239e5604",
                "data"),
}
OBSERVED = {"geiger": "2020-01-02", "arxivdb": "2026-12-29"}
FIELDS = ("mirror", "file", "bytes", "sha256")


@dataclass(frozen=True)
class File:
    mirror: str
    name: str
    size: int = 0
    checksum: str = ""

    def __post_init__(self) -> None:
        pattern = {
            "geiger": r"[A-Za-z0-9.-]+\.tsv\.xz",
            "arxivdb": r"\d{4}/\d{4}\.\d?xxxx\.jsonl",
        }[self.mirror]
        if not re.fullmatch(pattern, self.name):
            raise ValueError(f"invalid shard name {self.name!r}")

    @property
    def url(self) -> str:
        repo, commit, folder = MIRRORS[self.mirror]
        return f"https://raw.githubusercontent.com/{repo}/{commit}/{folder}/{self.name}"

    @property
    def path(self) -> Path:
        extension = ".gz" if self.name.endswith(".jsonl") else ""
        return CACHE / self.mirror / (self.name + extension)

    def fetch(self, offline: bool = False, git_blob: str | None = None) -> File:
        dest = self.path
        dest.parent.mkdir(exist_ok=True, parents=True)
        part = dest.with_suffix(dest.suffix + f".{os.getpid()}.part")
        is_json = self.name.endswith(".jsonl")
        if not dest.exists():
            if offline:
                raise FileNotFoundError(dest)
            for attempt in range(4):
                try:
                    # Finish the HTTP transfer before doing CPU-heavy compression.
                    # On busy hosts, deflating as bytes arrive can starve a large
                    # response long enough for the connection to be closed early.
                    with tempfile.SpooledTemporaryFile(max_size=4 << 20, dir=dest.parent) as raw:
                        with urllib.request.urlopen(self.url, timeout=60) as response:
                            length = response.getheader("Content-Length")
                            shutil.copyfileobj(response, raw, length=1 << 20)
                            if length and raw.tell() != int(length):
                                raise EOFError(f"short response for {self.name}")
                        raw.seek(0)
                        with (gzip.open(part, "wb", compresslevel=2) if is_json else
                              part.open("wb")) as out:
                            shutil.copyfileobj(raw, out, length=1 << 20)
                    break
                except (OSError, EOFError, http.client.HTTPException) as error:
                    code = getattr(error, "code", None)
                    if attempt == 3 or code not in {None, 429, 500, 502, 503, 504}:
                        raise
                    retry = getattr(error, "headers", {}).get("Retry-After", "0")
                    print(f"retrying {self.name}: {error}", file=sys.stderr, flush=True)
                    time.sleep(max(3 ** (attempt + 1), int(retry) if retry.isdigit() else 0))
        src = dest if dest.exists() else part
        size, h = 0, hashlib.sha256()
        if git_blob:
            if is_json:
                # Our cache stores each small shard as a single gzip member.
                with src.open("rb") as raw:
                    raw.seek(-4, os.SEEK_END)
                    length = int.from_bytes(raw.read(4), "little")
            else:
                length = src.stat().st_size
            git_hash = hashlib.sha1(f"blob {length}\0".encode(), usedforsecurity=False)
        with (gzip.open(src, "rb") if is_json else src.open("rb")) as f:
            for block in iter(lambda: f.read(1024 * 256), b""):
                if size == 0 and not block.startswith(b"{" if is_json else b"\xfd7zXZ\x00"):
                    raise ValueError(f"unexpected file type for {self.name}")
                h.update(block)
                if git_blob:
                    git_hash.update(block)
                size += len(block)
        if git_blob and git_hash.hexdigest() != git_blob:
            raise ValueError(f"Git blob mismatch for {src}")
        if size == 0 or (self.checksum and
                         (self.checksum != h.hexdigest() or self.size != size)):
            raise ValueError(f"metadata integrity check failed for {src}")
        if src == part:
            part.replace(dest)
        return File(self.mirror, self.name, size, h.hexdigest())


def read_manifest(path: Path = HERE / "metadata.tsv") -> list[File]:
    with path.open(encoding="utf-8", newline="") as f:
        rows = csv.DictReader(f, delimiter="\t")
        if tuple(rows.fieldnames or ()) != FIELDS:
            raise ValueError(f"invalid header for {path}")
        files = [File(row["mirror"], row["file"], int(row["bytes"]), row["sha256"])
                 for row in rows]
    if not files or len({f.url for f in files}) != len(files):
        raise ValueError("empty or duplicate mirror inventory")
    if not all(re.fullmatch(r"[0-9a-f]{64}", f.checksum) and f.size > 0 for f in files):
        raise ValueError("invalid mirror SHA-256 or size")
    return files


def discover() -> list[tuple[File, str]]:
    """Read file names and Git object IDs without downloading the repository's contents."""
    entries = []
    for key, (repo, commit, folder) in MIRRORS.items():
        with tempfile.TemporaryDirectory(dir=CACHE) as temp:
            git = ["git", "-C", temp]
            subprocess.run(git + ["init", "--quiet", "--bare"], check=True)
            subprocess.run(git + ["fetch", "--quiet", "--filter=blob:none", "--depth=1",
                                  f"https://github.com/{repo}.git", commit], check=True)
            lines = subprocess.check_output(git + ["ls-tree", "-r", commit, folder], text=True)
        for line in lines.splitlines():
            meta, path = line.split("\t", 1)
            if path.endswith((".tsv.xz", ".jsonl")):
                entries.append((File(key, path.removeprefix(folder + "/")), meta.split()[2]))
    return entries


def rebuild_inventory() -> None:
    """Write to ignored cache only. Never silently change the committed manifest."""
    CACHE.mkdir(parents=True, exist_ok=True)
    files = discover()
    print(f"Found {len(files)} mirror shards", flush=True)
    with (CACHE / "metadata.tsv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(FIELDS)
        for i, (file, blob) in enumerate(files, 1):
            checked = file.fetch(git_blob=blob)
            writer.writerow((file.mirror, file.name, checked.size, checked.checksum))
            stream.flush()
            print(i, file.name, checked.size, checked.checksum, flush=True)


if __name__ == "__main__":
    rebuild_inventory()
