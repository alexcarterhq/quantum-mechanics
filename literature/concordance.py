"""Look up reviewed textbook sections and Lean theorems in either direction."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from functools import lru_cache
from pathlib import Path

from . import classics

DATA = Path(__file__).with_suffix(".json")
ROOT = DATA.parent.parent
EDITIONS = ("dirac4", "landau3", "shankar2")
SYMBOL = re.compile(r"QM(?:\.[A-Za-z][A-Za-z_0-9]*)+")
HEADER = re.compile(r"^[ \t]*(?:@\[.*?\]\s*)?theorem\s+([\w.]+)", re.M)


@lru_cache(maxsize=64)
def _headers(path: Path) -> list[tuple[str, int]]:
    text = path.read_text(encoding="utf-8")
    return [(m[1], text.count("\n", 0, m.start()) + 1) for m in HEADER.finditer(text)]


def _declaration(item: dict, project: Path) -> dict:
    name, module, sig = (item[key] for key in ("name", "module", "signature"))
    if (not SYMBOL.fullmatch(name) or not SYMBOL.fullmatch(module)
            or not sig.removeprefix("@").startswith(name + " : ")
            or any(s in sig for s in ("\n", "\r", "/-", "-/"))):
        raise ValueError(f"invalid declaration record for {name!r}")
    path = Path(*module.split(".")).with_suffix(".lean")
    line = None
    # The standalone reader intentionally omits the Lean source tree.
    if (project / "QM").is_dir():
        matches = [n for suffix, n in _headers(project / path) if name.endswith("." + suffix)]
        if len(matches) != 1:
            raise ValueError(f"missing or ambiguous declaration {name} in {path}")
        line = matches[0]
    return dict(item, path=path.as_posix(), line=line)


def load(data: Path = DATA, inventory: Path = classics.REFERENCE, project: Path = ROOT) -> list[dict]:
    """Resolve only explicitly reviewed pairs. A keyword alone creates no link."""
    registry = json.loads(data.read_text(encoding="utf-8"))
    _headers.cache_clear()
    raw = inventory.read_bytes()
    if registry["inventory_sha256"] != hashlib.sha256(raw).hexdigest():
        raise ValueError("classical inventory changed, review the section links again")
    books = json.loads(raw)
    classics.validate(books)
    sections = {(book["key"], chapter["chapter"], section["number"]): (book, chapter, section)
                for book in books for chapter in book["chapters"] for section in chapter["sections"]}
    readings, keys, names = [], set(), set()
    for entry in registry["readings"]:
        key = entry["id"]
        if (key in keys or not re.fullmatch(r"[a-z-]+", key) or not entry["sections"]
                or not entry["declarations"] or not all(entry[field].strip()
                    for field in ("title", "hypotheses", "result", "scope"))):
            raise ValueError(f"incomplete or duplicate reading {key!r}")
        keys.add(key)
        seen, refs, theorems = set(), [], []
        for ref in entry["sections"]:
            place = ref["edition"], ref["chapter"], ref["section"]
            if place not in sections or place in seen:
                raise ValueError(f"unknown or duplicate section {place}")
            seen.add(place)
            book, chapter, section = sections[place]
            if ref["cue"] not in section["topics"]:
                raise ValueError(f"unverified section cue at {place}")
            refs.append(dict(ref, title=book["title"], revision=book["revision"],
                             chapter_sha256=chapter["sha256"], lines=section["lines"]))
        for item in entry["declarations"]:
            if item["name"] in names:
                raise ValueError(f"duplicate declaration {item['name']}")
            names.add(item["name"])
            theorems.append(_declaration(item, project))
        readings.append(dict(entry, sections=refs, declarations=theorems))
    if not readings:
        raise ValueError("empty concordance")
    return readings


def select(readings: list[dict], *, edition: str | None = None, chapter: int | None = None,
           section: str | None = None, theorem: str | None = None, topic: str | None = None) -> list[dict]:
    """Intersect filters and return only the anchors and declarations that matched."""
    if (chapter is not None or section is not None) and not edition:
        raise ValueError("specify --edition for a chapter or section")
    if chapter is not None and chapter < 1:
        raise ValueError("a chapter must be positive")
    number = None
    if section is not None:
        match = re.fullmatch(r"(?:([1-9][0-9]*)\.)?([1-9][0-9]*)", section)
        if not match:
            raise ValueError("use a section number or chapter.section")
        if match[1]:
            if chapter and chapter != int(match[1]):
                raise ValueError("chapter and section disagree")
            chapter = int(match[1])
        if chapter is None and edition != "dirac4":
            raise ValueError("specify chapter.section or add --chapter for this edition")
        number = int(match[2])
    if topic is not None and not topic.strip():
        raise ValueError("use a nonempty topic")
    result = []
    for row in readings:
        refs = [s for s in row["sections"] if (edition is None or s["edition"] == edition)
                and (chapter is None or s["chapter"] == chapter)
                and (number is None or s["section"] == number)]
        declarations = [d for d in row["declarations"] if theorem is None or d["name"] == theorem]
        if topic and not any(topic.strip().casefold() in label.casefold() for label in
                             [row["id"], row["title"], *(s["cue"] for s in refs)]):
            continue
        if refs and declarations:
            related = [d["name"] for d in row["declarations"] if d not in declarations]
            result.append(dict(row, sections=refs, declarations=declarations, related_theorems=related))
    return result


def summary(readings: list[dict]) -> dict:
    sections = {(s["edition"], s["chapter"], s["section"]) for r in readings for s in r["sections"]}
    return {"editions": len({place[0] for place in sections}), "sections": len(sections),
            "readings": len(readings), "theorems": sum(len(r["declarations"]) for r in readings)}


def lean_checks(readings: list[dict]) -> str:
    """Have Lean check declaration kind, module and pretty-printed type after a build."""
    items = [d for r in readings for d in r["declarations"]]
    imports = [f"import {m}" for m in sorted({d["module"] for d in items})]
    owners = ",\n    ".join(f"(`{d['name']}, `{d['module']})" for d in items)
    header = "\n".join([*imports, "import Lean", ""])
    check_owners = """
run_cmd do
  let env ← Lean.getEnv
  for (name, owner) in #[
    """ + owners + """
  ] do
    let some ci := env.find? name | throwError "Missing concordance declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing module for {name}"
    unless ci.isTheorem && env.header.moduleNames[idx]! == owner do
      throwError "Expected theorem {name} from {owner}"

"""
    guards = "\n".join(f"/-- info: {d['signature']} -/\n#guard_msgs (whitespace := lax) in\n"
                       f"#check @{d['name']}\n" for d in items)
    return header + check_owners + guards


def render(readings: list[dict], types: bool = False) -> str:
    blocks = []
    for entry in readings:
        lines = [entry["title"]]
        for ref in entry["sections"]:
            number = ref["section"]
            where = (f"chapter {ref['chapter']} §{number}" if ref["edition"] == "dirac4"
                     else f"{ref['chapter']}.{number}")
            lo, hi = ref["lines"]
            lines.append(f"  {ref['edition']} {where}   chapter{ref['chapter']}.tex L{lo}–L{hi}")
        if entry.get("related_theorems"):
            lines.append("The reading also uses " + ", ".join(entry["related_theorems"]) + ".")
        lines.extend(entry[k] for k in ("hypotheses", "result", "scope"))
        for declaration in entry["declarations"]:
            source = declaration["path"]
            if declaration["line"]:
                source += f" L{declaration['line']}"
            lines.append(f"  {declaration['name']}   {source}")
            if types:
                lines.append("    " + declaration["signature"])
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=EDITIONS)
    parser.add_argument("--chapter", type=int)
    parser.add_argument("--section", help="chapter.section or Dirac's printed section number")
    parser.add_argument("--theorem", help="fully qualified Lean theorem name")
    parser.add_argument("--topic", help="substring of a reading title, key or section cue")
    parser.add_argument("--types", action="store_true", help="include the Lean types in text output")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="complete records, including digests and types")
    mode.add_argument("--check", action="store_true", help="validate the concordance and print counts")
    mode.add_argument("--lean-checks", action="store_true", help="emit a Lean module checking the matches")
    args = parser.parse_args(argv)
    try:
        items = select(load(), edition=args.edition, chapter=args.chapter, section=args.section,
                       theorem=args.theorem, topic=args.topic)
        if args.json:
            print(json.dumps({"counts": summary(items), "readings": items}, indent=2, ensure_ascii=False))
        elif not items:
            print("No reviewed correspondence matches these filters.", file=sys.stderr)
        elif args.check:
            print(json.dumps(summary(items)))
        elif args.lean_checks:
            print(lean_checks(items), end="")
        else:
            print(render(items, args.types or args.theorem is not None))
        return 0 if items else 1
    except (ValueError, KeyError, TypeError, OSError) as exc:
        print(f"concordance: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
