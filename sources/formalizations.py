"""Find external Lean modules. The index reports upstream metadata only."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from contextlib import closing
from pathlib import Path

from literature import catalog, topics

FORMALIZATION = Path(__file__).with_suffix(".jsonl")
TOOLCHAIN = "leanprover/lean4:v4.36.0"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FIELDS = {"id", "version", "title", "revision", "source_license", "areas", "near", "axioms",
          "sorry_count", "sorry_in_definitions", "notes", "blobs", "modules", "focus"}
NAME = re.compile("[A-Za-z][A-Za-z0-9_]*(?:/[A-Za-z0-9_]+)*")
SHA1 = re.compile("[a-f0-9]{40}")
NOTICE = ("External Google DeepMind Formal Papers packages. Axiom and sorry counts are "
          "upstream reports. This crosswalk does not compile Lean or add local proofs or manuscripts.")


def status(text: str) -> dict:
    """Read only the fixed scalar and axiom forms used by the pinned release."""
    def field(key: str) -> str:
        values = re.findall(r'^    ' + key + r': "([^"\n]+)"$', text, re.M)
        if len(values) != 1:
            raise ValueError("missing or ambiguous source field " + key)
        return values[0]

    records = re.findall(r"^status:\n  axioms:\n((?:    - [^\n]+\n)+)"
                         r"  sorry_count: ([0-9]+)\n  sorry_in_definitions: ([0-9]+)$", text, re.M)
    if len(records) != 1 or text.splitlines().count('  license: "Apache-2.0"') != 1:
        raise ValueError("unexpected external status format or project license")
    items, count, definitions = records[0]
    axioms = []
    for line in items.splitlines():
        match = re.fullmatch(r'    - (["]?)([A-Za-z][A-Za-z0-9_.]*)\1', line)
        if not match:
            raise ValueError("unsupported axiom entry")
        axioms.append(match[2])
    return dict(id=field("arxiv"), version=field("arxiv_version"), source_license=field("license"),
                axioms=axioms, sorry_count=int(count), sorry_in_definitions=int(definitions))


def _valid_names(items) -> bool:
    return (isinstance(items, list) and bool(items)
            and all(isinstance(i, str) and NAME.fullmatch(i) for i in items)
            and len(set(items)) == len(items))


def _validate(r: dict) -> None:
    if (not isinstance(r, dict) or set(r) != FIELDS
            or not re.fullmatch(r"[0-9]{2}(?:0[1-9]|1[0-2])\.[0-9]{4,5}", r["id"])
            or not re.fullmatch("v[1-9][0-9]*", r["version"]) or not SHA1.fullmatch(r["revision"])
            or not r["title"].strip() or not r["source_license"].strip()
            or not _valid_names(r["near"]) or not _valid_names(r["areas"])
            or set(r["areas"]) - topics.RULES.keys()
            or not isinstance(r["modules"], dict) or not _valid_names(list(r["modules"]))
            or set(r["blobs"]) != {"formalization.yaml", "README.md", "lean-toolchain"}
            or not all(SHA1.fullmatch(s) for s in (*r["blobs"].values(), *r["modules"].values()))
            or not isinstance(r["axioms"], list) or not r["axioms"]
            or not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", s) for s in r["axioms"])
            or any(type(r[k]) is not int or r[k] < 0 for k in ("sorry_count", "sorry_in_definitions"))
            or r["notes"] is not None and (type(r["notes"]) is not int or r["notes"] < 1)):
        raise ValueError("invalid external package record")
    if r["focus"] is not None:
        module, line, name = r["focus"]
        if (module not in r["modules"] or type(line) is not int or line < 1
                or not re.fullmatch("[A-Za-z][A-Za-z0-9_']*", name)):
            raise ValueError("invalid external theorem anchor")


def load(path: Path = FORMALIZATION) -> list[dict]:
    records, seen, pins = [], set(), {}
    for raw in path.read_text(encoding="utf-8").splitlines():
        row = json.loads(raw)
        try:
            _validate(row)
        except (TypeError, AttributeError) as exc:
            raise ValueError("malformed external package record") from exc
        ident = row["id"]
        if ident in seen or pins.setdefault(ident[:2], row["revision"]) != row["revision"]:
            raise ValueError("duplicate external package or inconsistent year revision")
        seen.add(ident)
        records.append(row)
    if not records:
        raise ValueError("empty external package index")
    return records


def _module_path(row: dict, module: str) -> str:
    return "Papers/arxiv_" + row["id"].replace(".", "_") + "/" + module + ".lean"


def check_package(folder: Path, row: dict) -> int:
    """Check a user's local package files as data, without Git, Lean or network calls."""
    _validate(row)
    paths = dict(row["blobs"])
    paths.update({_module_path(row, m): h for m, h in row["modules"].items()})
    for path, digest in paths.items():
        target = folder
        for component in path.split("/"):
            if target.is_symlink():
                raise ValueError("unexpected package symlink")
            target = target / component
        if target.is_symlink() or not target.is_file() or target.stat().st_size > 16 * 1024**2:
            raise ValueError(f"missing or unsafe package file {path}")
        with target.open("rb") as stream:
            data = stream.read(16 * 1024**2 + 1)
        if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != digest:
            raise ValueError(f"external Git blob mismatch for {path}")
        if path == "formalization.yaml":
            if any(row[k] != v for k, v in status(data.decode()).items()):
                raise ValueError("external status mismatch")
        if path == "lean-toolchain" and data.decode().strip() != TOOLCHAIN:
            raise ValueError("external toolchain mismatch")
        if path == "README.md" and row["notes"]:
            lines = data.decode().splitlines()
            if (len(lines) < row["notes"]
                    or lines[row["notes"] - 1].strip().casefold() != "## formalization notes"):
                raise ValueError("external README anchor mismatch")
        if row["focus"] and path == _module_path(row, row["focus"][0]):
            _, line, name = row["focus"]
            lines = data.decode().splitlines()
            if line > len(lines) or not re.search(r"\btheorem " + name + r"\b", lines[line - 1]):
                raise ValueError("external declaration anchor mismatch")
    return len(paths)


def select(rows: list[dict], *, ident: str | None = None, query: str = "",
           near: str = "", area: str = "", module: str = "", featured: bool = False,
           standard_only: bool = False) -> list[dict]:
    key, version = catalog.normalize_id(ident) if ident else ("", "")
    near = near.removeprefix("QM.").replace(".", "/")
    selected = []
    for r in rows:
        if (key and r["id"] != key or version and version != r["version"]
                or area and area not in r["areas"] or featured and not r["focus"]
                or near and not any(n == near or n.startswith(near + "/") for n in r["near"])
                or module and not any(module.casefold() in m.casefold() for m in r["modules"])
                or query.casefold() not in r["title"].casefold()
                or standard_only and (set(r["axioms"]) - STANDARD or r["sorry_count"]
                                      or r["sorry_in_definitions"])):
            continue
        selected.append(r)
    return sorted(selected, key=lambda r: (not r["focus"], r["id"]))


def detail(row: dict, module: str = "") -> dict:
    key = row["id"]
    root = f"https://github.com/google-deepmind/formal-papers-20{key[:2]}"
    base = f"{root}/blob/{row['revision']}/arxiv/{key}"
    modules = {m: base + "/" + _module_path(row, m) for m in row["modules"]}
    result = {k: row[k] for k in ("id", "title", "version", "areas", "source_license")}
    result.update(article=f"https://arxiv.org/abs/{key}{row['version']}",
                  nearby_local_modules=["QM." + m.replace("/", ".") for m in row["near"]],
                  readme=base + "/README.md" + ("#formalization-notes" if row["notes"] else ""),
                  metadata=base + "/formalization.yaml",
                  modules={m: p for m, p in modules.items() if module.casefold() in m.casefold()},
                  reported={k: row[k] for k in ("axioms", "sorry_count", "sorry_in_definitions")},
                  extra_axioms=sorted(set(row["axioms"]) - STANDARD))
    if row["focus"]:
        m, line, name = row["focus"]
        result["example"] = dict(declaration=name, url=modules[m] + f"#L{line}")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="?", default="", help="literal substring of a paper title")
    parser.add_argument("--id", dest="ident", help="arXiv ID with optional exact version")
    parser.add_argument("--area", choices=sorted(topics.RULES))
    parser.add_argument("--near", default="", help="nearby local subject, e.g. QM.Zeno")
    parser.add_argument("--module", default="", help="substring of a remote module name")
    parser.add_argument("--featured", action="store_true", help="only entries with a declaration anchor")
    parser.add_argument("--standard-only", action="store_true",
                        help="upstream reports zero sorry and only standard axioms")
    parser.add_argument("--db", type=Path, help="check catalog titles and report local editions read-only")
    parser.add_argument("--coverage", choices=("with-text", "without-text"), help="requires --db")
    parser.add_argument("--check-package", type=Path, help="check local arxiv/ID package files, requires --id")
    parser.add_argument("--summary", action="store_true")
    parser.add_argument("--limit", type=int, default=4)
    parser.add_argument("--offset", type=int, default=0)
    args = parser.parse_args()
    if args.limit < 1 or args.offset < 0 or args.coverage and not args.db:
        parser.error("use a positive limit, nonnegative offset and --db for coverage")
    try:
        rows = select(load(), **{k: getattr(args, k) for k in
                                ("ident", "area", "query", "near", "module", "featured", "standard_only")})
    except ValueError as exc:
        parser.error(str(exc))
    result = dict(scope=NOTICE, upstream_toolchain=TOOLCHAIN, project_license="Apache-2.0")
    editions = {}
    if args.db:
        with closing(catalog.readonly(args.db)) as con:
            for r in rows:
                title = con.execute("SELECT title FROM papers WHERE id=? AND deleted=0", (r["id"],)).fetchone()
                if not title or title[0] != r["title"]:
                    parser.error("catalog title missing or changed for " + r["id"])
                editions[r["id"]] = [s[0] for s in con.execute(
                    "SELECT source FROM documents WHERE paper=? ORDER BY source", (r["id"],))]
        if args.coverage:
            rows = [r for r in rows if bool(editions[r["id"]]) == (args.coverage == "with-text")]
        result["papers_with_local_text"] = sum(bool(editions[r["id"]]) for r in rows)
    if args.check_package:
        if not args.ident or len(rows) != 1:
            parser.error("--check-package requires one matching --id")
        try:
            result["pinned_files_checked"] = check_package(args.check_package, rows[0])
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
    result.update(packages=len(rows), modules=sum(len(r["modules"]) for r in rows),
                  anchored=sum(bool(r["focus"]) for r in rows),
                  by_area=Counter(a for r in rows for a in r["areas"]),
                  extra_axioms=[r["id"] for r in rows if set(r["axioms"]) - STANDARD],
                  reported_sorry=[r["id"] for r in rows if r["sorry_count"] or r["sorry_in_definitions"]])
    if not args.summary:
        page = rows[args.offset:args.offset + args.limit]
        result["results"] = [detail(r, args.module) for r in page]
        if args.db:
            for r, item in zip(page, result["results"]):
                item["local_editions"] = editions[r["id"]]
        result["next_offset"] = args.offset + args.limit if len(rows) > args.offset + args.limit else None
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
