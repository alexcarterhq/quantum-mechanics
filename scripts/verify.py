#!/usr/bin/env python3
"""Build, audit transitive proof dependencies and check the scientific checklist."""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT / "checklist.json"
CLAIMS = ROOT / "literature" / "claims.json"
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|sorryAx|informal_lemma)\b")


def read(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def verify_tree() -> None:
    sources = sorted((ROOT / "QM").rglob("*.lean"))
    expected = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".") for p in sources}
    root = ROOT / "QM.lean"
    imported = re.findall(r"^public import (QM\.[.\w]+)$", root.read_text(encoding="utf-8"), re.M)
    if len(imported) != len(set(imported)) or expected != set(imported):
        raise ValueError(f"QM.lean must import each source once. Missing: {expected - set(imported)}. "
                         f"Extra: {set(imported) - expected}.")
    for path in [root, *sources]:
        text = path.read_text(encoding="utf-8")
        if not re.search(r"^module$", text, re.M):
            raise ValueError(f"{path} must be a Lean module")
        for n, line in enumerate(text.splitlines(), 1):
            if hit := FORBIDDEN.search(line.partition("--")[0]):
                raise ValueError(f"{path}:{n} contains prohibited token {hit[0]}")
    print(f"Found {len(sources)} QM sources. All are imported.", flush=True)


def run(*args: str) -> None:
    subprocess.run(args, cwd=ROOT, check=True)


def audit() -> tuple[dict[str, tuple[str, str]], str]:
    result = subprocess.run(["lake", "env", "lean", "tests/Audit.lean"],
                            cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    declarations = {}
    summary = ""
    for line in result.stdout.splitlines():
        if line.startswith("QM-DECL\t"):
            _, kind, module, name = line.split("\t")
            if name in declarations and declarations[name] != (kind, module):
                raise ValueError(f"ambiguous declaration {name}")
            declarations[name] = (kind, module)
        elif line.startswith("QM-AUDIT\t"):
            _, count, theorems, used = line.split("\t")
            summary = f"{count} declarations audited, {theorems} named theorems. Axioms {used}"
        else:
            print(line)
    if not declarations or not summary:
        raise ValueError("missing Lean audit output")
    return declarations, summary


def check_links(declarations: dict[str, tuple[str, str]]) -> None:
    claims, release = read(CLAIMS), read(RELEASE)
    ids = set()
    names = set()
    for claim in claims:
        if claim["id"] in ids or not claim["lean"]:
            raise ValueError(f"missing or duplicate claim links in {claim['id']}")
        ids.add(claim["id"])
        names.update(claim["lean"])
    if missing := names - declarations.keys():
        raise ValueError(f"unknown declaration in claims: {sorted(missing)}")
    results = set()
    requirement_ids = set()
    for req in release["requirements"]:
        if not req["results"] or req["id"] in requirement_ids:
            raise ValueError(f"missing or duplicate requirement {req['id']}")
        requirement_ids.add(req["id"])
        for name in req["results"]:
            if declarations.get(name, ("", ""))[0] != "theorem":
                raise ValueError(f"{req['id']} needs a named theorem, missing {name}")
            results.add(name)
    if not results:
        raise ValueError("empty release checklist")
    print(f"{len(ids)} literature claims resolve to {len(names)} declarations.")
    print(f"Release {release['version']} has {len(requirement_ids)} requirements "
          f"witnessed by {len(results)} named theorems.")


def main() -> None:
    # Physlib stores Lake artifacts. A checkout-local fallback also works
    # when the home directory is read-only on a build machine.
    os.environ.setdefault("LAKE_CACHE_DIR", str(ROOT / ".lake" / "cache"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", action="store_true",
                        help="also check the full local literature cache")
    parser.add_argument("--replay", action="store_true",
                        help="also replay QM modules using Lean's leanchecker")
    parser.add_argument("--list", type=Path, help="write the audited declaration list as TSV")
    options = parser.parse_args()
    verify_tree()
    run(sys.executable, "-m", "unittest", "discover", "-v")
    run("lake", "build", "QM")
    run("lake", "env", "lean", "tests/Predictions.lean")
    concordance = subprocess.check_output(
        [sys.executable, "-m", "literature.concordance", "--lean-checks"], cwd=ROOT)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=concordance, cwd=ROOT, check=True)
    declarations, summary = audit()
    print(summary)
    check_links(declarations)
    if options.replay:
        run("lake", "env", "leanchecker", "QM")
    if options.corpus:
        run(sys.executable, "-m", "literature", "check", "--require-mirror", "--require-links")
        run(sys.executable, "-m", "sources.verify")
    if options.list:
        options.list.write_text("kind\tmodule\tname\n" + "".join(
            f"{kind}\t{module}\t{name}\n" for name, (kind, module) in sorted(declarations.items())
        ), encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"verification failed: {error}")
