"""Index TeX and bibliographies in a pinned, independently reformatted archive."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sqlite3
import unicodedata
from collections import Counter
from contextlib import closing
from pathlib import Path

from .__main__ import checkout
from .rendered import article
from literature.catalog import DEFAULT_DB, connect, get_article, normalize_id
from literature.documents import decode, index_text, local_files

HERE = Path(__file__).parent
MANIFEST = HERE / "tex.jsonl"
ROOT = dict(repo="psu13/arxiv-psu", revision="639173e5b21dcfd287bc2190ff1ffa38a3dcd575",
            root=".", sparse=["*.tex", "*.bib"])
URL = f"https://github.com/{ROOT['repo']}/tree/{ROOT['revision']}"
RIGHTS = "Reformatted research copy, rights remain with the source. No republication."
KEY = "reformatted/"
FOLDER = re.compile(r"(?:(?P<archive>[a-zA-Z.-]+)-)?(?P<n>\d{4}\.\d{4,5}|\d{7})(?:v[1-9]\d*)?")
# The collection uses a few legacy names without their archive. Each proposed
# mapping must still agree with the manuscript title or its abstract.
LEGACY = {
    "0002145": "hep-th", "0205105": "hep-th", "0208072": "quant-ph", "0303056": "quant-ph",
    "0308038": "quant-ph", "0308039": "quant-ph", "0407116": "quant-ph", "0506065": "gr-qc",
    "0508097": "hep-ph", "0606146": "hep-th", "0611148": "hep-ph", "0703160": "quant-ph",
    "9311090": "hep-th", "9512027": "quant-ph", "9609006": "quant-ph",
}
# Inferred only when UTF-8 and any explicit TeX declaration failed. Original
# bytes, including bytes outside the chosen language, contribute to the hash.
CP1252 = {"1106.0280", "1211.5627", "1401.5656", "1501.06570", "1703.02140", "1901.02233",
          "1902.01989", "2006.15836", "hep-th-0012253", "math-ph-0505032v2", "math-ph-9904008"}
GREEK = {"ψ": "psi", "ω": "omega", "φ": "phi", "ϕ": "phi", "λ": "lambda", "π": "pi"}


def id_from_dir(name: str) -> str | None:
    if not (match := FOLDER.fullmatch(name)):
        return None
    number, archive = match["n"], match["archive"]
    if "." in number:
        return number if archive is None else None
    archive = archive or LEGACY.get(number)
    return f"{archive}/{number}" if archive else None


def normalize(s: str) -> str:
    """Title fingerprint for comparison. Preserve TeX Greek symbols."""
    s = unicodedata.normalize("NFKD", s).casefold()
    s = "".join(GREEK.get(c, c) for c in s)
    s = re.sub(r"(?m)(?<!\\)%[^\n]*", "", s)
    s = re.sub(r"\\(?:vspace|hspace|fontsize)\*?\s*\{[^{}]*\}|\\\\\s*\[[^\]]{1,24}\]", "", s)
    s = re.sub(r"\\(omega|psi|phi|lambda|pi|mip|cat|re|disco)\b", r"\1", s)
    s = re.sub(r"\\(?:[a-zA-Z]+|.)", "", s)
    return "".join(c for c in s if c.isalnum()).replace("schroedinger", "schrodinger")


def abstract_match(abstract: str, opening: str) -> bool:
    """Look for 200 consecutive matching alphanumerics after normalization.

    Use only the start of the manuscript. A title change is common between
    revisions. Do not infer a version number or search the bibliography.
    """
    key = normalize(abstract)
    for i in range(0, len(key) - 199, 40):
        block = key[i:i + 200]
        if len(set(block)) >= 13 and block in opening[:9000]:
            return True
    return False


def inspect(folder: Path, con: sqlite3.Connection) -> dict | None:
    ident = id_from_dir(folder.name)
    if not ident:
        return None
    title = article(con, ident)
    key = normalize(title)
    proof = ""
    openings = []
    encodings, digest = {}, hashlib.sha256()
    n = size = 0
    for name, kind, data in local_files(folder, "tex"):
        try:
            sha, text = decode(data, kind, name)
        except UnicodeDecodeError:
            codec = ("cp932" if folder.name == "1409.3575" else
                     "cp1252" if folder.name in CP1252 else "mac_roman")
            text = data.decode(codec)
            encodings[name] = codec
            sha = hashlib.sha256(data).hexdigest()
        digest.update(json.dumps([name, sha], ensure_ascii=False).encode() + b"\n")
        n += 1
        size += len(data)
        if kind == "tex" and not proof:
            opening = normalize(text[:200000])[:9000]
            if len(key) >= 9 and key in opening:
                proof = name
            else:
                openings.append((name, opening))
    result = dict(folder=folder.name, id=ident, match=proof, files=n, bytes=size,
                  sha256=digest.hexdigest(), encodings=encodings)
    if not proof:
        abstract = get_article(con, ident).get("abstract", "")
        for name, opening in openings:
            if abstract_match(abstract, opening):
                result.update(match=name, evidence="abstract")
                break
    return result


def read_manifest(file: Path = MANIFEST, *, include_unverified=False) -> list[dict]:
    seen = set()
    rows = []
    for line in file.read_text(encoding="utf-8").splitlines():
        e = json.loads(line)
        base, version = normalize_id(e["id"])
        if version or base != id_from_dir(e["folder"]) or e["folder"] in seen:
            raise ValueError(f"invalid manuscript identifier in {e['folder']}")
        if not re.fullmatch(r"[0-9a-f]{64}", e["sha256"]) or min(e["files"], e["bytes"]) < 1:
            raise ValueError(f"invalid manuscript digest or count for {base}")
        if "evidence" in e and (e["evidence"] != "abstract" or not e["match"]):
            raise ValueError(f"invalid evidence for {base}")
        seen.add(e["folder"])
        if e["match"] or include_unverified:
            rows.append(e)
    if not rows:
        raise ValueError("empty TeX inventory")
    return rows


def installed(con: sqlite3.Connection, e: dict) -> bool:
    row = con.execute("""SELECT revision,sha256,paper,
        (SELECT count(*) FROM files WHERE source=d.source)
        FROM documents d WHERE source=?""", (KEY + e["folder"],)).fetchone()
    return bool(row and tuple(row) == (ROOT["revision"], e["sha256"], e["id"], e["files"]))


def add(con: sqlite3.Connection, folder: Path, e: dict, force=False) -> bool:
    if not e["match"]:
        raise ValueError("missing manuscript identity evidence")
    if not force and installed(con, e):
        return False
    base = folder / e["folder"]
    with con:
        index_text(con, local_files(base, "tex"), source=KEY + base.name, title=article(con, e["id"]),
                   arxiv=e["id"], kind="paper", url=f"{URL}/{base.name}", license=RIGHTS,
                   revision=ROOT["revision"], encodings=e["encodings"])
        if not installed(con, e):
            raise ValueError(f"digest or count mismatch for {base.name}")
    return True


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--cache", type=Path, default=DEFAULT_DB.parent / "reading")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--inventory", type=Path, help="independently derive a comparison inventory")
    parser.add_argument("--only", nargs="+", help="unversioned arXiv identifiers")
    args = parser.parse_args()
    root = checkout(ROOT, args.cache, args.fetch)
    with closing(connect(args.db)) as con:
        if args.inventory:
            out = [item for d in sorted(root.iterdir()) if d.is_dir() and (item := inspect(d, con))]
            with args.inventory.open("x", encoding="utf-8") as handle:
                for row in out:
                    print(json.dumps(row, ensure_ascii=False, separators=(",", ":")), file=handle)
            print("Matched folders", sum(bool(r["match"]) for r in out), "of", len(out))
            return
        entries = read_manifest()
        if args.only:
            if set(args.only) - {e["id"] for e in entries}:
                parser.error("unknown manuscript in --only")
            entries = [e for e in entries if e["id"] in args.only]
        added = 0
        for i, e in enumerate(entries, 1):
            added += add(con, root, e, args.force)
            if i % 50 == 0:
                print(f"Checked {i}/{len(entries)} in {ROOT['repo']}", flush=True)
        print(json.dumps(dict(folders=len(entries), papers=len({r["id"] for r in entries}),
                              imported=added)))


if __name__ == "__main__":
    main()
