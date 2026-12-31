"""Build a structural concordance from locally available TeX transcriptions.

This analysis records locations and topic hits only. No chapter text, equations,
images or source PDFs are retained in the concordance. Never execute TeX.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

from .topics import cue_index, matches

HERE = Path(__file__).parent
REFERENCE = HERE / "classics.json"
CHAPTER = re.compile(r"(?m)^\s*\\chapter\*?\s*\{")
SECTION = re.compile(
    r"(?m)^[ \t]*\\(?:sect(?:\[[^\]\n]*\])?\{(\d+)\}|section\*?(?:\[[^\]\n]*\])?)\s*\{")
PAGE = re.compile(r"\\origpage\{(\d+)\}")
COMMENT = re.compile(r"(?m)(?<!\\)%[^\n]*")
TOPICS = cue_index()


def analyze(data: bytes, chapter: int) -> dict:
    """Use line spans in the original file. Page markers are printed-page cues."""
    text = COMMENT.sub("", data.decode("utf-8-sig"))
    if len(CHAPTER.findall(text)) != 1:
        raise ValueError(f"unexpected chapter structure in chapter {chapter}")
    sections = list(SECTION.finditer(text))
    pages = [int(n) for n in PAGE.findall(text)]
    # Page extents are observations, not an assertion about a printed edition.
    result = {"chapter": chapter, "sha256": hashlib.sha256(data).hexdigest(),
              "page_markers": [min(pages), max(pages)] if pages else [],
              "topics": sorted(t for a, ts in matches(text, TOPICS).items() if a != "gaps"
                               for t in ts),
              "sections": []}
    line_count = len(text.splitlines())
    for i, section in enumerate(sections):
        lo = section.start()
        hi = sections[i + 1].start() if i + 1 < len(sections) else len(text)
        first = text.count("\n", 0, lo) + 1
        last = text.count("\n", 0, hi) if hi < len(text) else line_count
        hits = matches(text[lo:hi], TOPICS)
        result["sections"].append({"number": int(section[1]) if section[1] else i + 1,
                                   "lines": [first, last],
                                   "topics": sorted(t for a, ts in hits.items() if a != "gaps"
                                                    for t in ts)})
    return result


def validate(books: list[dict]) -> None:
    """Check completeness of this fixed, independently identified reading set."""
    expected = {"dirac4": 12, "landau3": 18, "shankar2": 21}
    if len(books) != len(expected) or {b["key"] for b in books} != expected.keys():
        raise ValueError("incomplete classical reading set")
    for book in books:
        if not re.fullmatch("[a-f0-9]{40}", book["revision"]) or not book["title"].strip():
            raise ValueError("invalid revision or title")
        chapters = book["chapters"]
        if [c["chapter"] for c in chapters] != list(range(1, expected[book["key"]] + 1)):
            raise ValueError("unmatched chapter inventory")
        if book["key"] == "dirac4":
            if [s["number"] for c in chapters for s in c["sections"]] != list(range(1, 83)):
                raise ValueError("missing or out-of-order Dirac section")
        if book["key"] == "landau3" and sum(len(c["sections"]) for c in chapters) != 152:
            raise ValueError("missing Landau and Lifshitz section")
        for c in chapters:
            if not re.fullmatch("[a-f0-9]{64}", c["sha256"]):
                raise ValueError("invalid chapter digest")
            previous = 0
            for section in c["sections"]:
                first, last = section["lines"]
                if (first <= previous or first > last or previous and first != previous + 1
                        or section["number"] < 1):
                    raise ValueError("invalid section boundaries")
                previous = last
            if c["page_markers"] and (len(c["page_markers"]) != 2 or
                    not 0 < c["page_markers"][0] <= c["page_markers"][1]):
                raise ValueError("invalid original page markers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", type=Path, help="check a local folder of chapterN.tex files")
    parser.add_argument("--edition", choices=["dirac4", "shankar2", "landau3"])
    parser.add_argument("--topic", help="filter by substring of a topic label")
    args = parser.parse_args()
    if args.local and not args.edition:
        parser.error("--local requires --edition")
    books = json.loads(REFERENCE.read_text(encoding="utf-8"))
    validate(books)
    for book in books:
        if args.edition and args.edition != book["key"]:
            continue
        chapters = book["chapters"]
        if args.local:
            for entry in chapters:
                n = entry["chapter"]
                path = args.local / f"chapter{n}.tex"
                if path.is_symlink() or analyze(path.read_bytes(), n) != entry:
                    raise ValueError(f"chapter mismatch in {path}")
        if not args.topic:
            print(book["key"], len(chapters), "chapters",
                  sum(len(c["sections"]) for c in chapters), "section markers")
            continue
        for c in chapters:
            if not c["sections"] and any(args.topic.casefold() in topic.casefold()
                                         for topic in c["topics"]):
                print(book["key"], "chapter", c["chapter"])
            for sec in c["sections"]:
                if any(args.topic.casefold() in topic.casefold() for topic in sec["topics"]):
                    print(book["key"], "chapter", c["chapter"], "section", sec["number"],
                          f"L{sec['lines'][0]}-L{sec['lines'][1]}")


if __name__ == "__main__":
    main()
