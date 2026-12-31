"""Run from the repository root with python3 -m literature."""

from __future__ import annotations

import argparse
import csv
import json
import sqlite3
import subprocess
import sys
import tarfile
from contextlib import closing
from pathlib import Path

from . import catalog, documents


def arguments() -> argparse.ArgumentParser:
    from .topics import AREAS
    p = argparse.ArgumentParser(prog="python3 -m literature", description="Build a local QM bibliography")
    p.add_argument("--db", type=Path, default=catalog.DEFAULT_DB,
                   help="SQLite file, default literature/.cache/quantum.sqlite")
    commands = p.add_subparsers(dest="command", required=True)
    mirror = commands.add_parser("mirror", help="index the pinned public metadata archive")
    mirror.add_argument("--offline", action="store_true", help="use previously cached shards")
    load = commands.add_parser("import", help="ingest local Kaggle-style arXiv JSONL, optionally .gz/.xz")
    load.add_argument("path", type=Path)
    load.add_argument("--source", required=True, help="provenance label")
    load.add_argument("--as-of", required=True, help="YYYY-MM-DD observation date")
    load.add_argument("--sha256", help="expected digest of the input file")
    load.add_argument("--chunk-rows", type=int, default=10_000,
                      help="checkpoint interval in input lines (default 10000)")
    harvest = commands.add_parser("harvest", help="resume one all-category arXiv OAI-PMH harvest")
    harvest.add_argument("--name", required=True, help="stable name for this run")
    harvest.add_argument("--from", dest="start", help="first OAI modification date, inclusive")
    harvest.add_argument("--pages", type=int, help="stop after this many pages and keep a checkpoint")
    bulk = commands.add_parser("bulk", help="index an authorized local arXiv source or PDF tar")
    shards = commands.add_parser("shards", help="plan or resume a directory of local arXiv tar shards")
    for command in (bulk, shards):
        command.add_argument("path", type=Path, metavar="TAR" if command is bulk else "DIRECTORY")
        command.add_argument("--pdf", action="store_true", help="the archives contain arXiv PDFs")
        selection = command.add_mutually_exclusive_group()
        selection.add_argument("--all-indexed", action="store_true", help="include articles outside the queue")
        selection.add_argument("--paper", action="append", help="specific ID instead of queue, repeatable")
        command.add_argument("--metadata-license", help="only new texts with this exact catalog license")
        command.add_argument("--limit", type=int, help="stop after this many newly indexed texts")
        command.add_argument("--retry-failed", action="store_true", help="retry previous parsing failures")
    integrity = bulk.add_mutually_exclusive_group(required=True)
    integrity.add_argument("--sha256", help="expected SHA-256 of the outer tar")
    integrity.add_argument("--manifest", type=Path, help="trusted local source or PDF manifest XML")
    shards.add_argument("--manifest", required=True, type=Path, help="trusted local source or PDF manifest XML")
    shards.add_argument("--plan", action="store_true", help="read-only ranking, without opening any tar payload")
    shards.add_argument("--month", metavar="YYMM", help="consider only shards for this archive month")
    shards.add_argument("--progress", action="store_true", help="print per-shard milestones to stderr")
    shards.add_argument("--rehash", action="store_true", help="recheck bytes even for completed shards")
    read = commands.add_parser("parse", help="extract authorized local source files with locators")
    read.add_argument("path", type=Path)
    read.add_argument("--source", required=True, help="stable source key, e.g. hall")
    read.add_argument("--title", required=True)
    read.add_argument("--kind", required=True, choices=["book", "paper", "notes"])
    read.add_argument("--url", required=True)
    read.add_argument("--revision", required=True, help="edition, arXiv version or commit")
    read.add_argument("--license", required=True, help="source license or local access basis")
    read.add_argument("--paper", "--arxiv", help="corresponding arXiv identifier, if a paper")
    read.add_argument("--sha256", help="expected aggregate SHA-256 of the selected source files")
    read.add_argument("--format", choices=["auto", "tex", "md", "pdf", "txt", "bib", "html",
                                           "cnxml", "rst", "gutenberg"], default="auto")
    lookup = commands.add_parser("show", help="article metadata and provenance")
    lookup.add_argument("id")
    quick = commands.add_parser("lookup", help="look up one ID or URL without a database build")
    quick.add_argument("id")
    quick.add_argument("--offline", action="store_true", help="use verified cached files only")
    quick.add_argument("--plan", action="store_true", help="list metadata file and editions without access")
    quick.add_argument("--text", action="store_true", help="also obtain one eligible text edition")
    direct = quick.add_mutually_exclusive_group()
    direct.add_argument("--arxiv-pdf", action="store_true", help="request one PDF from arxiv.org")
    direct.add_argument("--local-pdf", type=Path, help="read a local arXiv PDF with a dated stamp")
    quick.add_argument("--sha256", help="expected raw digest for --arxiv-pdf or --local-pdf")
    quick.add_argument("--source", help="restrict the edition by its source key")
    quick.add_argument("--format", choices=["pdf", "html", "tex", "bib", "txt"])
    quick.add_argument("--locator")
    quick.add_argument("--contains")
    quick.add_argument("--offset", type=int, default=0)
    quick.add_argument("--limit", type=int, default=1)
    text = commands.add_parser("read", help="read local passages by arXiv ID, version or URL")
    text.add_argument("id", help="a bare ID or arXiv abstract, HTML or PDF URL")
    text.add_argument("--locator", help="exact location, for example p16, L12-L25 or '#S2.E1'")
    text.add_argument("--source", help="select one edition")
    text.add_argument("--path", help="select a file by its relative path in the edition")
    text.add_argument("--format", choices=["tex", "bib", "pdf", "html", "md", "txt", "cnxml", "rst"])
    text.add_argument("--contains", help="literal case-insensitive substring")
    text.add_argument("--limit", type=int, default=3, help="maximum passages in a result")
    text.add_argument("--offset", type=int, default=0, help="skip this many matching passages")
    locate = commands.add_parser("locate", help="find possible source archives for an indexed article")
    locate.add_argument("id")
    locate.add_argument("--manifest", type=Path, help="trusted local source or PDF manifest XML")
    locate.add_argument("--pdf", action="store_true", help="locate an arXiv PDF archive")
    search = commands.add_parser("search", help="find paper titles or parsed passages")
    search.add_argument("query", help="literal substring")
    search.add_argument("--scope", choices=["titles", "passages", "abstracts"], default="titles")
    search.add_argument("--selected", action="store_true", help="restrict metadata to reading queue")
    search.add_argument("--source", help="source key for passage searches")
    search.add_argument("--limit", type=int, default=10)
    index = commands.add_parser("index", help="build a separate optional SQLite FTS5 search index")
    index.add_argument("--force", action="store_true", help="rebuild even when the catalog is unchanged")
    index.add_argument("--progress", action="store_true", help="print build milestones to stderr")
    find = commands.add_parser("find", help="rank papers and parsed passages using FTS5")
    for command in (index, find):
        command.add_argument("--all", action="store_true", dest="all_articles",
                             help="use a distinct index of all active titles and abstracts only")
    find.add_argument("query", help="words to find, or an FTS5 expression with --expr")
    find.add_argument("--expr", action="store_true", help="enable FTS5 phrases, prefixes, AND, OR and NEAR")
    find.add_argument("--scope", choices=["abstracts", "passages", "both"])
    find.add_argument("--source", help="limit passages to this source key")
    find.add_argument("--limit", type=int, default=5, help="maximum results per scope")
    commands.add_parser("report", help="JSON counts with source, text, and theorem coverage separated")
    commands.add_parser("inventory", help="count identifier years and internal numeric gaps")
    commands.add_parser("normalize-citations", help="resolve supported legacy aliases after importing metadata")
    topics = commands.add_parser("topics", help="stream selected titles and abstracts by physics area")
    topics.add_argument("--area", choices=AREAS)
    topics.add_argument("--month", help="identifier month YYYY-MM")
    topics.add_argument("--query", help="case-insensitive literal in the title or abstract")
    topics.add_argument("--metadata-license", help="exact license as recorded in article metadata")
    topics.add_argument("--without-text", action="store_true", help="only articles without local text")
    topics.add_argument("--limit", type=int, default=0, help="show N newest examples, default counts only")
    topics.add_argument("--format", choices=["json", "markdown"], default="json")
    commands.add_parser("links", help="render physics statements and source links as Markdown")
    check = commands.add_parser("check", help="validate database integrity and citation links")
    check.add_argument("--require-links", action="store_true", help="require every cited edition and range")
    check.add_argument("--require-mirror", action="store_true", help="require every pinned metadata shard")
    commands.add_parser("lean-checks", help="emit a Lean audit input for the cited declarations")
    return p


def run(con: sqlite3.Connection, args: argparse.Namespace):
    if args.command == "mirror":
        return {"imported": catalog.mirror(con, args.offline)}
    if args.command == "import":
        return {"imported": catalog.load_json(con, args.path, args.source, args.as_of, args.sha256,
                                              chunk_rows=args.chunk_rows)}
    if args.command == "harvest":
        from .oai import harvest
        return harvest(con, args.name, args.start, args.pages)
    if args.command == "bulk":
        from .bulk import ingest
        return ingest(con, args.path, args.sha256, manifest=args.manifest, all_indexed=args.all_indexed,
                      papers=args.paper, metadata_license=args.metadata_license,
                      limit=args.limit, retry_failed=args.retry_failed, pdf=args.pdf)
    if args.command == "shards":
        from .bulk_shards import run as import_shards
        progress = (lambda s: print(s, file=sys.stderr, flush=True)) if args.progress else None
        return import_shards(con, args.path, args.manifest, pdf=args.pdf, month=args.month,
                             plan=args.plan, progress=progress, all_indexed=args.all_indexed,
                             metadata_license=args.metadata_license, papers=args.paper, limit=args.limit,
                             retry_failed=args.retry_failed, rehash=args.rehash)
    if args.command == "locate":
        from .bulk import locate
        return locate(con, args.id, args.manifest, pdf=args.pdf)
    if args.command == "parse":
        return documents.parse(con, args.path, source=args.source, title=args.title,
                               kind=args.kind, url=args.url, revision=args.revision,
                               license=args.license, fmt=args.format, arxiv=args.paper,
                               expected_sha256=args.sha256)
    if args.command == "show":
        return catalog.get_article(con, args.id)
    if args.command == "read":
        from .reading import read
        return read(con, args.id, source=args.source, path=args.path, fmt=args.format,
                    locator=args.locator, contains=args.contains, limit=args.limit, offset=args.offset)
    if args.command == "normalize-citations":
        return documents.normalize_citations(con)
    from .report import check, inventory, report, search
    if args.command == "inventory":
        return inventory(con)
    if args.command == "topics":
        from .topics import scan
        return scan(con, area=args.area, month=args.month, query=args.query,
                    metadata_license=args.metadata_license, without_text=args.without_text, limit=args.limit)
    if args.command == "search":
        return search(con, args.query, args.scope, args.limit, args.selected, args.source)
    return report(con) if args.command == "report" else check(con, args.require_links, args.require_mirror)


def main() -> int:
    args = arguments().parse_args()
    try:
        if args.command == "lookup":
            from .lookup import lookup
            result = lookup(args.id, offline=args.offline, text=args.text, plan=args.plan,
                            source=args.source, fmt=args.format, locator=args.locator,
                            contains=args.contains, offset=args.offset, limit=args.limit,
                            arxiv_pdf=args.arxiv_pdf, local_pdf=args.local_pdf, sha256=args.sha256)
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return 0
        if args.command == "lean-checks":
            from .report import lean_checks
            print(lean_checks())
            return 0
        if args.command == "links":
            from .report import links
            print(links(), end="")
            return 0
        if args.command in {"index", "find"}:
            from . import fts
            if args.command == "index":
                report_progress = (lambda line: print(line, file=sys.stderr, flush=True)) if args.progress else None
                result = fts.build(args.db, args.force, all_articles=args.all_articles, progress=report_progress)
            else:
                result = fts.find(args.db, args.query, scope=args.scope, source=args.source,
                                  limit=args.limit, expr=args.expr, all_articles=args.all_articles)
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return 0
        reads = {"check", "inventory", "locate", "read", "report", "search", "show", "topics"}
        if args.command == "shards" and args.plan:
            reads.add("shards")
        connect = catalog.readonly if args.command in reads else catalog.connect
        with closing(connect(args.db)) as con:
            result = run(con, args)
        if args.command == "topics" and args.format == "markdown":
            from .topics import markdown
            print(markdown(result), end="")
        else:
            print(json.dumps(result, ensure_ascii=False, indent=None if args.command == "topics" else 2))
        if args.command == "shards" and args.plan:
            return int(bool(result["no_candidate"]))
        if args.command in {"bulk", "shards"}:
            if result["counts"].get("failed") or (result["scanned_to_end"] and result["requested_not_seen"]):
                return 1
            if args.paper and any(result["counts"].get(key) for key in
                                  ("metadata_missing", "deleted", "license_unmatched")):
                return 1
        return 0
    except (OSError, EOFError, KeyError, TypeError, ValueError, RuntimeError, sqlite3.Error,
            csv.Error, subprocess.SubprocessError, tarfile.TarError) as error:
        print(f"literature: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
