"""Check out pinned, public source editions and index only their manuscript files."""
from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from urllib.parse import quote

from literature.catalog import DEFAULT_DB, connect
from literature.documents import parse

HERE = Path(__file__).parent


def checkout(entry: dict, cache: Path, fetch: bool) -> Path:
    repo, sha = entry["repo"], entry["revision"]
    path = (cache / repo.split("/")[1]).resolve()

    def git(*args: str, cwd: Path = path) -> str:
        return subprocess.check_output(["git", "-C", str(cwd), *args], text=True).strip()

    if not path.exists() and fetch:
        cache.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            work = Path(tmp) / "checkout"
            work.mkdir()
            git("init", "--quiet", cwd=work)
            sparse = entry.get("sparse")
            # A checkout after a blobless fetch must be able to lazily obtain
            # the selected files from a named promisor remote.
            git("remote", "add", "origin", f"https://github.com/{repo}.git", cwd=work)
            if sparse:
                git("config", "remote.origin.promisor", "true", cwd=work)
                git("config", "remote.origin.partialclonefilter", "blob:none", cwd=work)
            filters = ("--filter=blob:none",) if sparse else ()
            git("fetch", "--quiet", "--depth=1", *filters, "origin", sha, cwd=work)
            if sparse:
                git("sparse-checkout", "set", "--no-cone", *sparse, cwd=work)
            git("checkout", "--quiet", "--detach", sha, cwd=work)
            work.rename(path)
    if not (path / ".git").is_dir():
        raise FileNotFoundError(f"{repo} is missing from {cache}. Use --fetch to acquire it.")
    if git("rev-parse", "HEAD") != sha or git("status", "--porcelain", "--ignored",
                                              "--untracked-files=all", "--", entry["root"]):
        raise ValueError(f"Expected a clean {repo} at {sha} in {path}")
    return path / entry["root"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=DEFAULT_DB.parent / "reading")
    parser.add_argument("--fetch", action="store_true", help="download missing pinned repositories")
    parser.add_argument("--only", nargs="+", help="select source keys from reading.json")
    args = parser.parse_args()
    entries = json.loads((HERE / "reading.json").read_text(encoding="utf-8"))
    if args.only and set(args.only) - {e["source"] for e in entries}:
        parser.error("unknown source in --only")
    con = connect(args.db)
    try:
        for entry in entries:
            if args.only and entry["source"] not in args.only:
                continue
            folder = checkout(entry, args.cache, args.fetch)
            section = 'tree' if folder.is_dir() else 'blob'
            url = f'https://github.com/{entry["repo"]}/{section}/{entry["revision"]}'
            if entry["root"] != ".":
                url += "/" + quote(entry["root"])
            opts = {k: v for k, v in entry.items()
                    if k not in {"author", "repo", "root", "sha256", "sparse"}}
            indexed = parse(con, folder, url=url, expected_sha256=entry["sha256"], **opts)
            print(json.dumps(indexed), flush=True)
    finally:
        con.close()


if __name__ == "__main__":
    main()
