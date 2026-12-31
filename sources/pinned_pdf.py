"""Single-file retrieval shared by the pinned PDF collections."""
from __future__ import annotations

import hashlib
import os
import re
import tempfile
import urllib.request
from pathlib import Path
from urllib.parse import quote


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise ValueError("unexpected redirect for pinned PDF")


def _download(repo: str, revision: str, name: str, size: int) -> bytes:
    url = f"https://raw.githubusercontent.com/{repo}/{revision}/{quote(name)}"
    with urllib.request.build_opener(_NoRedirect()).open(url, timeout=60) as response:
        return response.read(size + 1)


def acquire(root: Path, row: dict, fetch: bool, pin: tuple[str, str], maximum: int) -> bytes:
    """Only publish complete, hash-checked cache files. Never overwrite a cached file."""
    name, size = row["file"], int(row["bytes"])
    repo, revision = pin
    if (not re.fullmatch(r"[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+", repo)
            or not re.fullmatch(r"[0-9a-f]{40}", revision)
            or not re.fullmatch(r"[a-zA-Z0-9()_-]+[.]pdf", name)):
        raise ValueError("invalid pinned PDF locator")
    path = root / name
    if not 0 < size <= maximum or root.is_symlink() or path.is_symlink():
        raise ValueError(f"unsafe cache path or size for {name}")
    missing = not path.exists()
    if missing:
        if not fetch:
            raise FileNotFoundError(f"{path} missing, use --fetch")
        data = _download(repo, revision, name, size)
    else:
        if not path.is_file() or path.stat().st_size != size:
            raise ValueError(f"unexpected cached PDF: {path}")
        with path.open("rb") as f:
            data = f.read(size + 1)
    if (len(data) != size or not data.startswith(b"%PDF-") or
            hashlib.sha256(data).hexdigest() != row["sha256"]):
        raise ValueError(f"PDF size, format or digest mismatch for {name}")
    if missing:
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as temp:
            staged = Path(temp) / "checked.pdf"
            staged.write_bytes(data)
            os.link(staged, path)
    return data
