"""Verify pinned arXiv PDFs with article notices, and independent physics text extractions."""
from __future__ import annotations

import re
import sqlite3
from pathlib import Path

from literature import arxiv_pdf, catalog, documents
from . import manybody, rendered, research, stamped

KEY = "preprint/"
MANIFEST = Path(__file__).with_suffix(".tsv")
PINS = {
    "gororoba": ("Oichkatzelesfrettschen/gororoba-documents-public",
                 "03e272c98b401d1293d61ade6392cecad858cd25"),
    "legacy": ("nelsonco/phys_categorizer", "3f80e330546e4123b900d7ed19a7e2f39d14340d"),
    "nexus": ("NibidaGhimire/nexus", "f95ccef6e4fca9de62a5e7819ffac81142f32601"),
}
# Check the public repository's own per-file provenance against a pinned copy.
RECEIPT = dict(file="manifest.tsv", bytes=657857,
               blob="21598d5a6e759e292de7293b48196283bfa99c32",
               sha256="6ef949d1361a31aca6a9555de498add0f4fa033507a31a1176b392215d2b7612")
LICENSES = {"CC-BY-4.0", "CC-BY-SA-4.0", "CC0-1.0",
            "http://creativecommons.org/licenses/by/4.0/",
            "https://creativecommons.org/licenses/by/4.0/",
            "http://creativecommons.org/licenses/publicdomain/"}
MAX_PDF = 15 * 1024**2
MAX_TEXT = 1500000
HEADER = ["repo", "folder", "notice", *manybody.HEADER]
LEGACY = re.compile(r"physics/\d{2}(?:0[1-9]|1[0-2])\d{3}")
SUBJECT = re.compile(r"physics/physics\.(?:atom-ph|optics|atm-clus|chem-ph|comp-ph|gen-ph|"
                     r"ed-ph|hist-ph|pop-ph|class-ph)")


def path(row: dict) -> str:
    return row["folder"] + "/" + row["file"]


def url(row: dict) -> str:
    repo, revision = PINS[row["repo"]]
    return f"https://github.com/{repo}/blob/{revision}/{path(row)}"


def rights(row: dict) -> str:
    repo, revision = PINS[row["repo"]]
    if row["repo"] == "gororoba":
        origin = (f"Archived arXiv PDF. {repo} reports {row['license']} for this file. "
                  f"See https://github.com/{repo}/blob/{revision}/manifest.tsv#{row['notice']}.")
    else:
        cue = f" See {row['notice']} for a rights-related line." if row["notice"] else ""
        origin = (f"PDF text extraction from {repo}. Local research copy. "
                  f"No dataset-wide reuse license verified.{cue} "
                  f"Marked {row['glyphs']} nonprinting characters with U+FFFD.")
    return (f"{origin} Check https://arxiv.org/abs/{row['id']}{row['version']} and the "
            "article's own terms before reuse.")


def _filename_version(row: dict) -> str:
    number = row["id"].removeprefix("physics/")
    suffix = "pdf" if row["repo"] == "gororoba" else "txt"
    match = re.fullmatch(re.escape(number) + r"(v[1-9][0-9]*)\." + suffix, row["file"])
    if not match:
        raise ValueError("invalid preprint filename")
    return match[1]


def _validate(row: dict) -> None:
    if (set(row) != set(HEADER) | {"edition"} or row["repo"] not in PINS
            or type(row["bytes"]) is not int or type(row["glyphs"]) is not int
            or not 0 <= row["glyphs"] <= row["bytes"] // 100
            or row["identity"] not in {"title-author", "abstract", "title-stamp"}
            or row["identity"] == "title-stamp" and not row["version"]
            or row["notice"] and not re.fullmatch(r"L[1-9][0-9]{0,7}", row["notice"])
            or not re.fullmatch("[0-9a-f]{40}", row["blob"])
            or not re.fullmatch("[0-9a-f]{64}", row["sha256"])
            or row["edition"] != rendered.edition([row])):
        raise ValueError("invalid preprint evidence or digest")
    legacy = row["repo"] == "legacy"
    if (not LEGACY.fullmatch(row["id"]) if legacy else
            "/" in row["id"] or not manybody.IDENT.fullmatch(row["id"])):
        raise ValueError("invalid preprint identifier")
    version = _filename_version(row)
    if row["version"] and version != row["version"]:
        raise ValueError("filename and verified version disagree")
    if row["repo"] == "gororoba":
        if (not 0 < row["bytes"] <= MAX_PDF or row["glyphs"] or not row["notice"]
                or row["license"] not in LICENSES or not row["version"]
                or not re.fullmatch(r"(?:physics|mathematics|computer-science)/[a-z0-9-]+", row["folder"])):
            raise ValueError("invalid licensed PDF locator")
    elif (not 0 < row["bytes"] <= MAX_TEXT or row["license"]
          or legacy and not SUBJECT.fullmatch(row["folder"])
          or not legacy and row["folder"] != "detection/arxiv_texts"):
        raise ValueError("invalid text extraction locator")


def read_manifest(path: Path = MANIFEST) -> list[dict]:
    return manybody.read_renderings(path, HEADER, _validate, "preprint")


def check_receipt(data: bytes, row: dict) -> None:
    """Check the indicated physical line, including its original URL and license evidence."""
    lines = data.split(b"\n")
    i = int(row["notice"][1:]) - 1
    if (not 0 < i < len(lines)
            or lines[0] != b"sha256\tbytes\tpath\tsource_url\tlicense\tlicense_evidence\tkind"):
        raise ValueError("unknown PDF license receipt")
    fields = lines[i].decode("utf-8").split("\t")
    ref = row["id"] + row["version"]
    if (len(fields) != 7 or fields[:3] != [row["sha256"], str(row["bytes"]), path(row)]
            or fields[3] not in {f"https://arxiv.org/abs/{ref}", f"https://arxiv.org/pdf/{ref}"}
            or fields[4] != row["license"] or not fields[5].strip() or fields[6] != "preprint"):
        raise ValueError(f"PDF provenance mismatch for {ref}")


def acquire(root: Path, row: dict, fetch: bool = False) -> bytes:
    _validate(row)
    pin = PINS[row["repo"]]
    if row["repo"] == "gororoba":
        receipt = manybody.stage_blob(root, RECEIPT, fetch, *pin, RECEIPT["file"])
        check_receipt(receipt, row)
    return manybody.stage_blob(root, row, fetch, *pin, path(row))


def identity(data: bytes, paper: dict, row: dict) -> tuple[str, str, int, str]:
    """Use content evidence in addition to the ID embedded in each path."""
    expected = _filename_version(row)
    if row["repo"] == "gororoba":
        page = arxiv_pdf.first_page(data)
        version = arxiv_pdf.check_first_page(page, paper["id"], expected)
        return version, manybody.match(paper, page), 0, row["notice"]
    _, start, _, glyphs = manybody.opening(data, "txt")
    text = data.decode("utf-8-sig")
    page = text.partition("\f")[0].replace("\r\n", "\n")
    # Old PDFs often leave a single space between groups of vertical characters.
    margin = re.sub(r"(?m)^[ \t]+$", "", page)
    for run in research.VERTICAL.findall(margin):
        stamp = "".join(run.split())[::-1]
        if stamp.lower().startswith("arxiv:"):
            if not stamped.STAMP.fullmatch(stamp):
                raise ValueError("invalid preprint margin stamp")
            page += "\n" + stamp
    version = arxiv_pdf.check_first_page(page, paper["id"], expected) if stamped.STAMP.search(page) else ""
    basis = manybody.match(paper, start, allow_header_title=bool(version))
    notice = research.NOTICE.search(text)
    cue = "L" + str(text.count("\n", 0, notice.start()) + 1) if notice else ""
    return version, ("title-stamp" if basis == "title-header" else basis), glyphs, cue


def installed(con: sqlite3.Connection, row: dict) -> bool:
    return manybody.installed_file(con, row, KEY + row["id"], PINS[row["repo"]][1],
                                   url(row), rights(row))


def add(con: sqlite3.Connection, root: Path, row: dict, force: bool = False, *,
        fetch: bool = False, check: bool = False) -> bool:
    if check and (force or fetch):
        raise ValueError("read-only preprint check cannot replace or fetch")
    paper = catalog.get_article(con, row["id"])
    if paper["deleted"]:
        raise ValueError(f"deleted paper {row['id']}")
    data = acquire(root, row, fetch)
    if identity(data, paper, row) != (row["version"], row["identity"], row["glyphs"], row["notice"]):
        raise ValueError(f"preprint evidence changed for {row['id']}")
    if not force and installed(con, row):
        return False
    if check:
        raise ValueError(f"preprint missing or mismatched for {row['id']}")
    fmt = Path(row["file"]).suffix[1:]
    with con:
        documents.index_text(con, iter([(row["file"], fmt, data)]), source=KEY + row["id"],
                             title=paper["title"], kind="paper", url=url(row), revision=PINS[row["repo"]][1],
                             license=rights(row), arxiv=row["id"],
                             extracted_glyphs=row["glyphs"] if fmt == "txt" else None)
        if not installed(con, row):
            raise ValueError(f"incomplete preprint parse for {row['id']}")
    return True


def main() -> None:
    manybody.run(__doc__, "preprints", read_manifest, acquire, add, formats=("pdf", "txt"))


if __name__ == "__main__":
    main()
