"""Individual TeX and BibTeX fingerprints for on-demand access to pinned editions."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
from pathlib import Path, PurePosixPath

from literature import catalog, documents
from . import july, proofs, publisher, reformatted, rendered

MANIFEST = Path(__file__).with_suffix(".tsv")
HEADER = ["source", "file", "bytes", "sha256"]


def editions(*, include_proofs: bool = True, include_july: bool = True) -> dict[str, dict]:
    entries = {x["source"]: x for x in json.loads(MANIFEST.with_name("reading.json").read_text())
               if "arxiv" in x}
    for r in reformatted.read_manifest():
        source = reformatted.KEY + r["folder"]
        entries[source] = dict(reformatted.ROOT, source=source, root=r["folder"], arxiv=r["id"],
                               fmt="tex", sha256=r["sha256"], files=r["files"], bytes=r["bytes"],
                               encodings=r["encodings"], license=reformatted.RIGHTS)
    for r in publisher.read_manifest():
        source = publisher.KEY + r["id"]
        entries[source] = dict(source=source, root=publisher.FOLDER + "/" + r["file"],
                               arxiv=r["id"], revision=publisher.REVISION, repo=publisher.REPO,
                               fmt="tex", sha256=r["edition"], files=r["files"], package=r,
                               version=r["version"], license=publisher.RIGHTS, author="Quantum")
    if include_proofs:
        for r in proofs.read_manifest():
            source = proofs.KEY + r["id"]
            entries[source] = dict(source=source, root=proofs.folder(r), arxiv=r["id"],
                                   revision=proofs.REVISION, repo=proofs.REPO, fmt="tex",
                                   sha256=r["edition"], files=1, bytes=r["bytes"], proof=r,
                                   version=r["version"], license=proofs.rights(r),
                                   author="Archived author TeX")
    if include_july:
        for r in july.read_manifest():
            source = july.KEY + r["id"]
            entries[source] = dict(source=source, root=july.folder(r), arxiv=r["id"],
                                   revision=july.REVISION, repo=july.REPO, fmt="tex",
                                   sha256=r["edition"], files=len(r["files"]), july=r,
                                   bytes=sum(p["bytes"] for p in r["files"]),
                                   license=july.RIGHTS, author="Archived TeX")
    return entries


def read_manifest(path: Path = MANIFEST, *, include_proofs: bool = True,
                  include_july: bool = True) -> dict[str, list[dict]]:
    expected = editions(include_proofs=include_proofs, include_july=include_july)
    table = {key: [] for key in expected}
    seen = set()
    with path.open(encoding="utf-8", newline="") as fp:
        reader = csv.DictReader(fp, fieldnames=None, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise ValueError("invalid manuscript file header")
        for row in reader:
            if None in row or not all(row.values()):
                raise ValueError("incomplete manuscript file record")
            key, name = row["source"], row["file"]
            file = PurePosixPath(name)
            if (key not in expected or key.startswith((proofs.KEY, july.KEY))
                    or (key, name) in seen or file.is_absolute()
                    or ".." in file.parts or name != str(file)
                    or not re.fullmatch(r"[a-zA-Z0-9_. /+-]+[.](?:tex|bib|bbl|txt)", name, re.I)
                    or not re.fullmatch("[a-f0-9]{64}", row["sha256"])
                    or not 0 <= int(row["bytes"]) <= documents.MAX_TEXT_BYTES
                    or int(row["bytes"]) == 0 and row["sha256"] != hashlib.sha256().hexdigest()):
                raise ValueError(f"duplicate or invalid file {name!r}")
            table[key].append(row)
            seen.add((key, name))
    for key, entry in expected.items():
        parts = table[key]
        # The proof archive's independent manifest already pins its one file.
        if proof := entry.get("proof"):
            parts.append(dict(source=key, file=proofs.FILE, bytes=str(proof["bytes"]),
                              sha256=proof["sha256"]))
        if article := entry.get("july"):
            parts.extend(dict(source=key, file=p["file"], bytes=str(p["bytes"]),
                              sha256=p["sha256"]) for p in article["files"])
        if not parts or rendered.edition(parts) != entry["sha256"]:
            raise ValueError(f"manuscript digest mismatch for {key}")
        if (len(parts) != entry.get("files", len(parts)) or
                "bytes" in entry and sum(int(r["bytes"]) for r in parts) != entry["bytes"]):
            raise ValueError(f"manuscript size mismatch for {key}")
    return table


def generate(path: Path, cache: Path) -> None:
    with path.open("x", encoding="utf-8", newline="") as fp:
        writer = csv.writer(fp, delimiter="\t", lineterminator="\n")
        writer.writerow(HEADER)
        for name, edition in sorted(editions(include_proofs=False, include_july=False).items()):
            root = cache / edition["repo"].split("/")[1] / edition["root"]
            if package := edition.get("package"):
                data = publisher.acquire(cache.parent / "publisher", package)
                members = publisher.unpack(package["file"], data)
            else:
                members = documents.local_files(root, edition["fmt"])
            for rel, _, data in members:
                writer.writerow([name, rel, len(data), hashlib.sha256(data).hexdigest()])
    read_manifest(path)


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=catalog.DEFAULT_DB.parent / "reading")
    p.add_argument("--write", type=Path, help="regenerate a fresh table from local source files")
    args = p.parse_args()
    if args.write:
        generate(args.write, args.cache)
    data = read_manifest(args.write or MANIFEST)
    print(json.dumps(dict(editions=len(data), files=sum(map(len, data.values())))))


if __name__ == "__main__":
    main()
