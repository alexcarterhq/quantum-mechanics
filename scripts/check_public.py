#!/usr/bin/env python3
"""Review the complete Git index for accidental disclosure. Never print matched contents."""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
MAX_BYTES = 2 * 1024 * 1024
SOURCE_SUFFIXES = {".lean", ".py", ".toml", ".md", ".json", ".jsonl", ".tsv", ".yaml", ".yml"}
SPECIAL = {".gitignore", "literature/.gitignore", "lean-toolchain", "LICENSE", "NOTICE",
           "third_party/Physlib-LICENSE", ".github/CODEOWNERS"}
LOCAL = {".cache", ".lake", ".ssh", ".aws", ".venv", "node_modules", "__pycache__",
         "downloads", "corpus", "credentials.json", "secrets.json", "declarations.tsv"}
PATTERNS = {
    "private key": re.compile(r"-----BEGIN (?:[A-Z0-9]+ )*PRIVATE KEY-----"),
    "service token": re.compile(
        r"\b(?:gh[oprsu]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{32,}|"
        r"(?:AKIA|ASIA)[A-Z0-9]{16}|sk-(?:proj-)?[A-Za-z0-9_-]{32,}|xox[baprs]-[\w-]{20,})"),
    "credential in URL": re.compile(r"https?://[^\s/@:]+:[^\s/@]+@", re.I),
    "authorization value": re.compile(r"\bauthorization:\s*(?:bearer|basic)\s+[\w./+=-]{12,}", re.I),
    "embedded credential": re.compile(
        r"""(?i)["']?(?:api[_-]?key|access[_-]?token|password|client[_-]?secret)["']?"""
        r"""\s*[:=]\s*["'][\w/+=.-]{10,}["']"""),
    "direction override or binary data": re.compile(r"[\x00\u202a-\u202e\u2066-\u2069]"),
}


def path_error(path: str, mode: str) -> str | None:
    if mode not in {"100644", "100755"}:
        return "symlink or non-file entry"
    if any(ord(c) < 32 for c in path) or "\\" in path or ".." in PurePosixPath(path).parts:
        return "unsafe path"
    p = PurePosixPath(path.lower())
    if any(part in LOCAL or part == ".env" or part.startswith(".env.") for part in p.parts):
        return "local data or configuration"
    if path not in SPECIAL and p.suffix not in SOURCE_SUFFIXES:
        return "outside the source file types"
    return None


def content_error(blob: bytes) -> str | None:
    if len(blob) > MAX_BYTES:
        return "oversize file"
    try:
        data = blob.decode("utf-8")
    except UnicodeDecodeError:
        return "non-UTF-8 data"
    if data.startswith(("%PDF-", "SQLite format 3", "version https://git-lfs.github.com/spec/")):
        return "database, document or large-file pointer"
    for label, pattern in PATTERNS.items():
        if pattern.search(data):
            return label
    return None


def check_index(root: Path = ROOT) -> tuple[int, list[str]]:
    """Read indexed blobs by object ID, including staged changes absent from disk."""
    entries = subprocess.check_output(["git", "ls-files", "--stage", "-z"], cwd=root)
    issues = []
    count = 0
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=root,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        assert proc.stdin is not None and proc.stdout is not None
        for entry in entries.split(b"\0"):
            if not entry:
                continue
            record, raw = entry.split(b"\t", 1)
            mode, oid, stage = record.split()
            path = raw.decode("utf-8", "surrogateescape")
            count += 1
            error = "unresolved merge" if stage != b"0" else path_error(path, mode.decode())
            if error is None:
                proc.stdin.write(oid + b"\n")
                proc.stdin.flush()
                header = proc.stdout.readline().split()
                if header[:2] != [oid, b"blob"] or len(header) != 3:
                    raise ValueError("missing Git blob")
                size = int(header[2])
                if size > MAX_BYTES:
                    # Consume the entire record without holding a large file in memory.
                    remaining = size
                    while remaining:
                        chunk = proc.stdout.read(min(remaining, 65536))
                        if not chunk:
                            raise ValueError("short Git blob")
                        remaining -= len(chunk)
                    error = "oversize file"
                else:
                    error = content_error(proc.stdout.read(size))
                if proc.stdout.read(1) != b"\n":
                    raise ValueError("malformed Git response")
            if error is not None:
                issues.append(f"{path!a} — {error}")
        proc.stdin.close()
        if proc.wait():
            raise ValueError("git cat-file failed")
    if not count:
        raise ValueError("empty Git index")
    return count, issues


def main() -> int:
    count, issues = check_index()
    for issue in issues:
        print(f"Review {issue}", file=sys.stderr)
    print(f"Checked {count} indexed files. {len(issues)} findings.")
    return int(bool(issues))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Index check failed. {exc}")
