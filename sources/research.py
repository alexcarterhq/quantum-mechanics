"""Check archived physics article renderings from three independent research datasets."""
from __future__ import annotations

import re
import sqlite3
from pathlib import Path

from literature import catalog, documents
from . import manybody, rendered, stamped

KEY = "research/"
MANIFEST = Path(__file__).with_suffix(".tsv")
PINS = {
    "dabi": ("dabi-team/someData", "74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170"),
    "tree": ("MLPgroup/Derivation-Tree", "79da7d8ae5cf332f645529dfc8a9088b7e3060d1"),
    "search": ("G4ng-of-Four/arxiv-search-engine", "8505b29f971f228e5f94b8e92ad3fe9093bf514a"),
}
FOLDERS = {
    "dabi": {"data/AR", "data/Software", "data/deeplearning", "data/machinelearning"},
    "tree": {"articles"},
    "search": {"candidate_corpus/html"},
}
MAX_BYTES = 3 * 1024**2
HEADER = ["repo", "folder", *manybody.HEADER]
# Some text extractions put each character of the rotated margin on its
# own line, in reverse reading order. Start at a reversed four-digit year.
VERTICAL = re.compile(r"(?m)^[0-9]\n[0-9]\n[09]\n[12]\n(?:[^\s]?\n){15,130}a$")
LINK = re.compile(
    r"""(?:href|content)\s*=\s*["'](?:https?://(?:ar5iv\.labs\.)?arxiv\.org)?/(?:html|abs|pdf)/"""
    r"""((?:\d{4}\.\d{4,5}|[a-z.-]+/\d{7})(?:v\d+)?)/?["']""", re.I)
NOTICE = re.compile(r"©|creative commons|creativecommons\.org|copyright|all rights reserved", re.I)


def path(row: dict) -> str:
    return row["folder"] + "/" + row["file"]


def url(row: dict) -> str:
    repo, revision = PINS[row["repo"]]
    return f"https://github.com/{repo}/blob/{revision}/{path(row)}"


def rights(row: dict) -> str:
    repo = PINS[row["repo"]][0]
    kind = "Extracted PDF text" if row["repo"] == "dabi" else "Archived LaTeXML"
    notice = f" See the notice at {row['license']}." if row["license"] else ""
    loss = f" Replaced {row['glyphs']} nonprinting characters including form feeds." if row["glyphs"] else ""
    return (f"{kind} from {repo}, local research copy.{loss}{notice} "
            "No dataset-wide reuse license verified. Check the article's own terms and "
            f"https://arxiv.org/abs/{row['id']}{row['version']} before reuse.")


def _validate(row: dict) -> None:
    if (set(row) != set(HEADER) | {"edition"} or row["repo"] not in PINS
            or row["folder"] not in FOLDERS[row["repo"]]
            or row["identity"] not in {"title-author", "abstract"}
            or type(row["glyphs"]) is not int or type(row["bytes"]) is not int
            or not 0 < row["bytes"] <= MAX_BYTES or not 0 <= row["glyphs"] <= row["bytes"] // 100
            or not re.fullmatch("[0-9a-f]{40}", row["blob"])
            or not re.fullmatch("[0-9a-f]{64}", row["sha256"])
            or row["edition"] != rendered.edition([row])):
        raise ValueError("invalid research article metadata or hash")
    modern = manybody.IDENT.fullmatch(row["id"]) and "/" not in row["id"]
    if row["repo"] == "dabi":
        if (not modern or row["file"] != row["id"] + ".txt"
                or row["version"] and not re.fullmatch("v[1-9][0-9]*", row["version"])
                or row["license"] and not re.fullmatch("L[1-9][0-9]*", row["license"])):
            raise ValueError("invalid research text locator")
    else:
        # ar5iv header URLs identify the article but omit the revision, even
        # when the search dataset assigns a version to the filename.
        if row["version"] or row["license"] or row["glyphs"]:
            raise ValueError("unexpected research HTML metadata")
        if row["repo"] == "search":
            if not modern or not re.fullmatch(re.escape(row["id"]) + r"v[1-9][0-9]*\.html", row["file"]):
                raise ValueError("invalid search HTML locator")
        elif ((not modern and not re.fullmatch(r"(?:cond-mat|quant-ph)/\d{2}(?:0[1-9]|1[0-2])\d{3}", row["id"]))
              or row["file"] != row["id"].replace("/", "") + ".html"):
            raise ValueError("invalid derivation HTML locator")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    return manybody.read_renderings(path, HEADER, _validate, "research")


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    _validate(row)
    return manybody.stage_blob(root, row, fetch, *PINS[row["repo"]], path(row))


def identity(data: bytes, paper: dict, fmt: str) -> tuple[str, str, str, int]:
    if len(data) > MAX_BYTES:
        raise ValueError("research rendering too large")
    header, start, label, glyphs = manybody.opening(data, fmt)
    ident = paper["id"]
    version = ""
    if fmt == "txt":
        text = data.decode("utf-8-sig")
        page = text.partition("\f")[0].replace("\r\n", "\n")
        dates = []
        for run in VERTICAL.findall(page):
            stamp = "".join(run.split())[::-1]
            if stamp.lower().startswith("arxiv:"):
                if not stamped.STAMP.fullmatch(stamp):
                    raise ValueError("invalid vertical stamp")
                dates.append(stamp)
        version = manybody._version(ident, "\n".join([page, *dates]), False)
        if notice := NOTICE.search(text):
            label = "L" + str(text.count("\n", 0, notice.start()) + 1)
    elif (label or any(link != ident for link in LINK.findall(header))
          or stamped.STAMP.search(header)):
        raise ValueError(f"unexpected or conflicting HTML header for {ident}")
    return version, manybody.match(paper, start), label, glyphs


def installed(con: sqlite3.Connection, row: dict) -> bool:
    return manybody.installed_file(con, row, KEY + row["id"], PINS[row["repo"]][1],
                                   url(row), rights(row))


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    if check and (force or fetch):
        raise ValueError("read-only research check cannot replace or fetch")
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError(f"deleted paper {row['id']}")
    data = acquire(root, row, fetch)
    fmt = Path(row["file"]).suffix[1:]
    if identity(data, paper, fmt) != (row["version"], row["identity"], row["license"], row["glyphs"]):
        raise ValueError(f"research provenance changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"research edition missing or mismatched for {row['id']}")
    with con:
        documents.index_text(con, iter([(row["file"], fmt, data)]), source=KEY + row["id"],
                             title=paper["title"], kind="paper", url=url(row), revision=PINS[row["repo"]][1],
                             license=rights(row), arxiv=row["id"],
                             extracted_glyphs=row["glyphs"] if fmt == "txt" else None)
        if not installed(con, row):
            raise ValueError(f"incomplete research parse for {row['id']}")
    return True


def main() -> None:
    manybody.run(__doc__, "research", read_manifest, acquire, add)


if __name__ == "__main__":
    main()
