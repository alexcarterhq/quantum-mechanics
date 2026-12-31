"""Build a deterministic source or single-paper reader distribution, excluding all caches."""

from __future__ import annotations

import argparse
import hashlib
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PATHS = ("QM", "literature", "sources", "scripts", "tests", "docs", "third_party")
MANIFESTS = ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "checklist.json",
             "README.md", "QM.lean", ".gitignore", "CONTRIBUTING.md", "AGENTS.md",
             "SECURITY.md", "CODE_OF_CONDUCT.md", ".github/PULL_REQUEST_TEMPLATE.md",
             ".github/CODEOWNERS")
SUFFIXES = {".md", ".lean", ".py", ".json", ".tsv", ".jsonl"}


def collect(reader: bool):
    for name in ("LICENSE", "NOTICE"):
        yield name, ROOT / name
    if reader:
        yield "README.md", ROOT / "literature/Lookup.md"
    else:
        for name in MANIFESTS:
            yield name, ROOT / name
    for root in (("literature", "sources") if reader else PATHS):
        for p in (ROOT / root).iterdir() if reader else (ROOT / root).rglob("*"):
            rel = p.relative_to(ROOT)
            if (p.is_symlink() or not p.is_file() or "__pycache__" in rel.parts
                    or any(a.startswith(".") for a in rel.parts if a != ".gitignore")):
                continue
            if reader and (p.suffix not in {".json", ".jsonl", ".py", ".tsv"}
                           or p.name.startswith("test_")):
                continue
            if p.suffix in SUFFIXES or p.name.endswith("LICENSE") or p.name == ".gitignore":
                yield rel.as_posix(), p


def package(output: Path, reader: bool) -> None:
    prefix = "arxiv-lookup" if reader else "quantum-mechanics"
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as out:
        paths = sorted(collect(reader))
        if len(paths) != len({name for name, _ in paths}):
            raise ValueError("duplicate path")
        for name, file in paths:
            data = file.read_bytes()
            if name.endswith(".py"):
                compile(data, name, "exec")
            entry = zipfile.ZipInfo(prefix + "/" + name)
            entry.external_attr = 0o100644 << 16
            out.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(output) as check:
        if check.testzip():
            raise RuntimeError("damaged package")
    print(len(paths), "source files", output.stat().st_size, "bytes",
          hashlib.sha256(output.read_bytes()).hexdigest(), output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader", action="store_true", help="single-paper lookup and inventories only")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    package(args.output, args.reader)
