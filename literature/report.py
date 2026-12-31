"""Keep article, document, passage and theorem counts deliberately separate."""

from __future__ import annotations

import json
import re
import sqlite3
import zlib
from contextlib import nullcontext
from pathlib import Path
from urllib.parse import quote

from .snapshot import HERE, read_manifest


def registry(path: Path) -> list[dict]:
    return json.loads(path.read_text(encoding="utf-8"))


def claims() -> list[dict]:
    return registry(HERE / "claims.json")


def article_reference(claim: dict) -> str:
    """Link reviewed PDF pages or HTML fragments to the exact pinned file."""
    from sources import collections, journal, labs, manybody, preprints, reformatted, rendered, research, stamped
    source = claim["source"]
    filename = claim["path"]
    version = claim.get("version", "")
    external = source.startswith((journal.KEY, labs.KEY, research.KEY))
    if source.startswith(rendered.KEY):
        ident = source.removeprefix(rendered.KEY)
        entries = rendered.read_manifest().get(ident, [])
        repo, revision = rendered.ROOT["repo"], rendered.ROOT["revision"]
        path = f"{rendered.ROOT['root']}/{filename}"
    elif source.startswith(manybody.KEY):
        ident = source.removeprefix(manybody.KEY)
        entries = [r for r in manybody.read_manifest() if r["id"] == ident]
        if (len(entries) != 1 or not filename.endswith(".html")
                or claim.get("edition_sha256") != entries[0]["edition"]):
            raise ValueError(f"unverified many-body HTML edition for {claim['id']}")
        repo, revision = manybody.REPO, manybody.REVISION
        path = "sources/" + filename
    elif source.startswith(preprints.KEY):
        ident = source.removeprefix(preprints.KEY)
        entries = [r for r in preprints.read_manifest() if r["id"] == ident]
        if (len(entries) != 1 or not filename.endswith(".pdf") or claim.get("paper") != ident
                or claim.get("edition_sha256") != entries[0]["edition"]):
            raise ValueError(f"unverified archived PDF edition for {claim['id']}")
        repo, revision = preprints.PINS[entries[0]["repo"]]
        path = preprints.path(entries[0])
    elif source.startswith(research.KEY):
        ident = source.removeprefix(research.KEY)
        entries = [r for r in research.read_manifest() if r["id"] == ident]
        if (len(entries) != 1 or not filename.endswith(".html") or version or claim.get("doi")
                or claim.get("paper") != ident or claim.get("edition_sha256") != entries[0]["edition"]):
            raise ValueError(f"unverified research HTML edition for {claim['id']}")
        url = research.url(entries[0])
        revision = research.PINS[entries[0]["repo"]][1]
    elif source.startswith(collections.KEY):
        ident = source.removeprefix(collections.KEY)
        entries = [r for r in collections.read_manifest() if r["id"] == ident]
        repo, revision = collections.repository(filename)
        path = filename
    elif external:
        if source.startswith(labs.KEY):
            ident = source.removeprefix(labs.KEY)
            entries = [r for r in labs.read_manifest() if r["id"] == ident]
            url = labs.url(entries[0]) if entries else ""
        else:
            entries = [r for r in journal.read_manifest() if journal.KEY + r["file"][:-4] == source]
            ident = entries[0]["id"] if entries else ""
            url = journal.url(entries[0]) if entries else ""
        if (len(entries) != 1 or entries[0]["doi"] != claim.get("doi", "")
                or claim.get("paper") != ident or
                claim.get("edition_sha256") != rendered.edition(entries)):
            raise ValueError(f"unverified published edition for {claim['id']}")
        revision = (labs.PINS if source.startswith(labs.KEY) else journal.PINS)[entries[0]["repo"]][1]
    elif source.startswith(stamped.KEY):
        folder = source.removeprefix(stamped.KEY)
        ident = reformatted.id_from_dir(folder)
        entries = [dict(r, file=folder + ".pdf") for r in stamped.read_manifest()
                   if r["folder"] == folder]
        repo, revision = reformatted.ROOT["repo"], reformatted.ROOT["revision"]
        path = folder + "/" + filename
    else:
        raise ValueError(f"unrecognized rendering in {claim['id']}")
    if (claim["revision"] != revision or claim.get("paper", Path(filename).stem) != ident or
            ((not external or version) and not re.fullmatch(r"v[1-9]\d*", version))
            or "lines" in claim or not claim["locators"]):
        raise ValueError(f"invalid article locator for {claim['id']}")
    if not external:
        url = f"https://github.com/{repo}/blob/{revision}/{quote(path)}"
    links = [f"[{claim['author']}, {filename}]({url})",
             f"[arXiv {ident}{version}](https://arxiv.org/abs/{ident}{version})"]
    if external and claim.get("doi"):
        links.append(f"[DOI {claim['doi']}](https://doi.org/{quote(claim['doi'])})")
    for loc in claim["locators"]:
        if filename.endswith(".pdf") and re.fullmatch(r"p[1-9]\d*", loc):
            address = (url.replace("github.com/", "raw.githubusercontent.com/", 1)
                       .replace("/blob/", "/", 1) if external else f"https://arxiv.org/pdf/{ident}{version}")
            links.append(f"[PDF page {loc[1:]}]({address}#page={loc[1:]})")
        elif filename.endswith(".html") and re.fullmatch(r"#[\w.-]+(?:~(?:[2-9]|[1-9]\d+))?", loc):
            # A LaTeXML equation group can yield several indexed passages.
            # The local occurrence suffix distinguishes them inside the database.
            anchor, _, occurrence = loc.partition("~")
            label = f"{anchor}, passage {occurrence}" if occurrence else anchor
            if external:
                # A GitHub blob view displays markup. HTML element IDs only
                # work inside the archived file and the local passage reader.
                links.append(f"Archived HTML locator `{loc}`")
            else:
                links.append(f"[{label}](https://arxiv.org/html/{ident}{version}{anchor})")
        else:
            raise ValueError(f"invalid passage locator for {claim['id']}")
    if not any(e["file"] == filename and e.get("version", "") == version
               and e["sha256"] == claim["sha256"] for e in entries):
        raise ValueError(f"article version or file digest mismatch in {claim['id']}")
    return " · ".join(links)


def links() -> str:
    """Cross-reference the claim ledger with the public editions, even offline."""
    editions = {item["source"]: item for item in registry(HERE.parent / "sources" / "reading.json")}
    groups = {}
    items = claims()
    if any(c["source"].startswith("archive/") for c in items):
        from sources import archives
        for entry in archives.read_manifest():
            if entry["format"] in {"tex", "typ"}:
                repo, rev = archives.PINS[entry["repo"]]
                editions[archives.KEY + entry["id"]] = dict(
                    repo=repo, revision=rev, root=archives._base(entry), arxiv=entry["id"],
                    author="Archived TeX" if entry["format"] == "tex" else "Typst transcription",
                    sha256=entry["sha256"], members=entry["files"])
    if any(c["source"].startswith("reformatted/") for c in items):
        from sources.reformatted import ROOT, KEY, read_manifest as tex_manifest
        for entry in tex_manifest():
            editions[KEY + entry["folder"]] = dict(
                ROOT, root=entry["folder"], arxiv=entry["id"],
                author="Reformatted TeX", sha256=entry["sha256"],
            )
    if any(c["source"].startswith("manybody/") and "lines" in c for c in items):
        from sources import manybody
        for row in manybody.read_manifest():
            if row["file"].endswith(".txt"):
                editions[manybody.KEY + row["id"]] = dict(
                    repo=manybody.REPO, revision=manybody.REVISION, root="sources",
                    arxiv=row["id"], author="Extracted text", sha256=row["edition"],
                    version=row["version"], members=[row])
    if any(c["source"].startswith(("research/", "preprint/")) and "lines" in c for c in items):
        from sources import preprints, research
        for archive in (research, preprints):
            for row in archive.read_manifest():
                if row["file"].endswith(".txt"):
                    repo, revision = archive.PINS[row["repo"]]
                    editions[archive.KEY + row["id"]] = dict(
                        repo=repo, revision=revision, root=row["folder"],
                        arxiv=row["id"], author="Extracted text", sha256=row["edition"],
                        version=row["version"], members=[row])
    if any(c["source"].startswith(("publisher/", "proof/", "july/")) for c in items):
        from sources import manuscripts
        table = manuscripts.read_manifest()
        for key, entry in manuscripts.editions().items():
            if "package" in entry or "proof" in entry or "july" in entry:
                editions[key] = dict(entry, members=table[key])
    for claim in items:
        groups.setdefault(claim["id"].split(".")[0], []).append(claim)
    lines = [
        "# Physics claims and their sources", "",
        "Each entry pairs a reading passage with a mathematical statement and its assumptions. "
        "Some entries strengthen the source result or work out a specific prediction. "
        "Postulates specify the physical model. The Lean declarations include definitions "
        "as well as theorems.", "",
        "The [machine-readable ledger](claims.json) pins file hashes, line ranges, PDF pages "
        "and HTML fragments. "
        "See the [verification instructions](README.md#checking-the-claims) for source "
        "and compiler checks.", "",
    ]
    for group, items in groups.items():
        lines += [f"## {group.capitalize()}", ""]
        for claim in items:
            if "locators" in claim:
                reference = article_reference(claim)
            else:
                reference = line_reference(claim, editions[claim["source"]])
            decls = ", ".join(f"`{name}`" for name in claim["lean"])
            lines += [f"### {claim['id']} · {claim['kind']}", "", claim["statement"], "",
                      claim["hypotheses"], "", reference, "", decls, ""]
    return "\n".join(lines)


def line_reference(claim: dict, edition: dict) -> str:
    if edition["revision"] != claim["revision"]:
        raise ValueError(f"edition mismatch in {claim['id']}")
    path = Path(edition["root"])
    if "members" in edition:
        if ("edition_sha256" not in claim or not any(
                m["file"] == claim["path"] and m["sha256"] == claim["sha256"]
                for m in edition["members"])):
            raise ValueError(f"manuscript member digest mismatch in {claim['id']}")
        if not path.name.endswith(".tar.gz"):
            path = path / claim["path"]
    elif path.name != claim["path"]:
        path = path / claim["path"]
    first, last = claim["lines"]
    url = f"https://github.com/{edition['repo']}/blob/{edition['revision']}/{quote(path.as_posix())}"
    if not path.name.endswith(".tar.gz"):
        url += f"#L{first}-L{last}"
    if "edition_sha256" in claim and (claim["edition_sha256"] != edition["sha256"]
                                     or claim["paper"] != edition["arxiv"]):
        raise ValueError(f"manuscript digest or identifier mismatch in {claim['id']}")
    title = claim.get("author", edition["author"]).replace("[", r"\[").replace("]", r"\]")
    span = f"line {first}" if first == last else f"lines {first}–{last}"
    reference = f"[{title}, {Path(claim['path']).name}, {span}]({url})"
    if ident := edition.get("arxiv"):
        ident += edition.get("version", "")
        reference += f" · [arXiv {ident}](https://arxiv.org/abs/{ident})"
    return reference


def claim_links(con: sqlite3.Connection) -> dict[str, str]:
    """Validate a reading locator against a local edition if available."""
    links = {}
    for claim in claims():
        key, revision = claim["source"], claim["revision"]
        current = con.execute(
            """SELECT d.revision, f.sha256 AS digest, d.paper, d.sha256 AS edition FROM documents d
               LEFT JOIN files f ON d.source=f.source AND f.path=? WHERE d.source=?""",
            (claim["path"], key),
        ).fetchone()
        if current is None:
            status = "source_missing"
        elif current[0] != revision:
            status = "different_revision"
        elif current["digest"] != claim["sha256"]:
            status = "file_mismatch"
        elif "edition_sha256" in claim and (current["edition"] != claim["edition_sha256"]
                                           or current["paper"] != claim["paper"]):
            status = "edition_mismatch"
        elif "locators" in claim:
            matches = current["paper"] == claim.get("paper", Path(claim["path"]).stem) and all(
                con.execute("SELECT 1 FROM passages WHERE source=? AND path=? AND locator=?",
                            (key, claim["path"], loc)).fetchone() for loc in claim["locators"]
            )
            status = "located" if matches else "locator_missing"
        else:
            rows = con.execute(
                "SELECT locator FROM passages WHERE source=? AND path=?", (key, claim["path"])
            )
            # Claims can span paragraphs. Check both endpoints in the same file.
            first, last = claim["lines"]
            endpoints = {first, last}
            for row in rows:
                match = re.fullmatch(r"L(\d+)-L(\d+)", row[0])
                if match:
                    endpoints = {n for n in endpoints if not int(match[1]) <= n <= int(match[2])}
            status = "locator_missing" if endpoints else "located"
        links[claim["id"]] = status
    return links


# Keep each IN query as a single indexed column. In particular, a subquery
# filter on documents would rebuild the entire ID list per bulk member.
READING = """(reason <> '' OR id IN (SELECT paper FROM citations)
            OR coalesce(id IN (SELECT paper FROM documents),0))"""


def report(con: sqlite3.Connection) -> dict:
    """Keep counts on the same read snapshot while ingestion is running."""
    if con.in_transaction:
        return _report(con)
    with con:
        con.execute("BEGIN")
        return _report(con)


def inventory(con: sqlite3.Connection, sample_size: int = 200) -> dict:
    """Count archived identifier slots, including any tombstones. No text scan."""
    if sample_size <= 0:
        raise ValueError("sample size must be positive")
    legacy, modern, months, gaps = {}, {}, set(), {}
    examples = []
    with (nullcontext() if con.in_transaction else con):
        if not con.in_transaction:
            con.execute("BEGIN")
        rows = con.execute("""
            SELECT instr(id,'/')>0 AS old, substr(id,instr(id,'/')+1,4) AS yymm,
                   count(*),min(CAST(substr(id,6) AS INTEGER)),max(CAST(substr(id,6) AS INTEGER)),
                   min(length(id)),max(length(id))
            FROM papers INDEXED BY papers_by_selection GROUP BY old,yymm ORDER BY old,yymm
        """)
        for old, stamp, n, least, last, shortest, longest in rows:
            month = int(stamp[2:])
            if not 1 <= month <= 12:
                raise ValueError(f"invalid identifier month {stamp}")
            year = int(stamp[:2]) + (1900 if stamp[:2] >= "91" else 2000)
            group = legacy if old else modern
            group[year] = group.get(year, 0) + n
            if old:
                continue
            months.add(year * 12 + month - 1)
            width = 4 if stamp < "1501" else 5
            if least < 1 or shortest != longest or shortest != 5 + width:
                raise ValueError(f"unexpected identifier shape in {stamp}")
            if last == n:
                continue
            gaps[stamp] = last - n
            if len(examples) == sample_size:
                continue
            present = {int(r[0][5:]) for r in con.execute(
                "SELECT id FROM papers WHERE id>=? AND id<?", (stamp + ".", stamp + "/"))}
            for seq in range(1, last + 1):
                if seq not in present:
                    examples.append(f"{stamp}.{seq:0{width}d}")
                    if len(examples) == sample_size:
                        break
    missing = [f"{i // 12:04d}-{i % 12 + 1:02d}" for i in
               range(min(months, default=0), max(months, default=0)) if i not in months]
    return {"legacy_by_id_year": dict(sorted(legacy.items())), "numeric_by_id_year": modern,
            "numeric_months": len(months), "missing_numeric_months_between_endpoints": missing,
            "unused_numeric_slots": sum(gaps.values()), "slots_by_month": gaps,
            "slot_examples": examples}


def _report(con: sqlite3.Connection) -> dict:
    def query(sql: str) -> list[dict]:
        return [dict(r) for r in con.execute(sql)]

    # Count through the selection index. Only the few referenced articles need
    # point lookups to avoid counting a keyword match and a citation twice.
    kinds = query("""SELECT reason, deleted, count(*) AS n FROM papers
                     GROUP BY reason,deleted""")
    reasons = {k["reason"]: k["n"] for k in kinds if not k["deleted"]}
    linked = query("""SELECT p.id,p.reason,d.source FROM papers p
                    LEFT JOIN documents d ON p.id=d.paper
                    WHERE p.deleted=0 AND p.id IN
                    (SELECT paper FROM citations UNION SELECT paper FROM documents)""")
    extra = len({x["id"] for x in linked if not x["reason"]})
    selected = sum(n for k, n in reasons.items() if k) + extra
    parsed = len({x["id"] for x in linked if x["source"]})
    docs = query("""SELECT source,kind,paper,revision,sha256,
                    (SELECT count(*) FROM files f WHERE f.source=d.source) AS files,
                    (SELECT count(*) FROM passages p WHERE p.source=d.source) AS passages
                    FROM documents d ORDER BY source""")
    indexed_books = {d["source"]: d["revision"] for d in docs if d["kind"] == "book"}
    books = {}
    for b in registry(HERE / "books.json"):
        version = indexed_books.get(b["source"])
        books[b["source"]] = ("missing" if version is None else
                              "parsed" if version == b["edition"] else "different_edition")
    return {
        "metadata": {
            "unique_articles": sum(reasons.values()),
            "deleted": sum(k["n"] for k in kinds if k["deleted"]),
            "quant_ph": reasons.get("quant-ph", 0),
            "other_categories_keyword": reasons.get("keyword", 0),
            "additional_linked": extra,
            "selected": selected,
            "indexed_with_text": parsed,
            "selected_without_text": selected - parsed,
            "batches": query("""SELECT label, min(observed) AS first_date,
                               max(observed) AS last_date,count(*) AS files_or_pages,
                               sum(rows_seen) AS input_rows, sum(rows_kept) AS retained_rows
                               FROM batches GROUP BY label ORDER BY label"""),
            "oai": query("""SELECT name,started,datestamp,complete,pages,last_response
                         FROM harvests ORDER BY name"""),
            "unfinished_imports": query("""SELECT label,locator,observed,sha256,lines,rows_kept
                    FROM imports JOIN batches USING(batch) WHERE complete=0 ORDER BY batch"""),
        },
        "text": {
            "documents": docs,
            "files": sum(d["files"] for d in docs),
            "passages": sum(d["passages"] for d in docs),
            "unique_arxiv_citations": con.execute(
                "SELECT count(DISTINCT paper) FROM citations").fetchone()[0],
            "unresolved_arxiv_citations": con.execute(
                """SELECT count(DISTINCT c.paper) FROM citations c
                   LEFT JOIN papers p ON p.id=c.paper WHERE p.id IS NULL OR p.deleted""").fetchone()[0],
            "unresolved_citation_sample": query(
                """SELECT c.paper,c.source,c.path,c.locator FROM citations c
                   LEFT JOIN papers p ON p.id=c.paper WHERE p.id IS NULL OR p.deleted
                   ORDER BY c.paper,c.source,c.path,c.locator LIMIT 20"""),
            "canonical_editions": books,
            "bulk_members": query("""SELECT archive_sha256,status,count(*) AS n FROM bulk_members
                                  GROUP BY archive_sha256,status ORDER BY archive_sha256,status"""),
        },
        "claim_locators": claim_links(con),
        "lean_declarations_linked": len({n for c in claims() for n in c["lean"]}),
    }


def search(con: sqlite3.Connection, query: str, scope: str, limit: int, selected: bool,
           source: str | None) -> list[dict]:
    if not query.strip() or limit < 1:
        raise ValueError("a nonempty query and positive limit are required")
    params = []
    where = []
    if scope == "passages":
        if selected:
            raise ValueError("--selected applies to article metadata")
        if source:
            where.append("source=?")
            params.append(source)
        table = "passages"
        fields = "source,path,locator,kind,content"
        column = "content"
        order = "source,path,locator"
    else:
        if source:
            raise ValueError("--source applies to passages")
        table = "papers"
        fields = "id,title,categories,reason"
        column = "title"
        order = "id"
        where.append("deleted=0")
        if selected:
            where.append(READING)
        if scope == "abstracts":
            con.create_function("abstract", 1, lambda d: json.loads(zlib.decompress(d))["abstract"])
            column = "abstract(details)"
    con.create_function("matches", 1, lambda s: query.casefold() in s.casefold())
    where.append(f"matches({column})")
    params.append(limit)
    sql = f"SELECT {fields} FROM {table} WHERE {' AND '.join(where)} ORDER BY {order} LIMIT ?"
    result = [dict(r) for r in con.execute(sql, params)]
    for row in result:
        if "content" in row:
            body = row.pop("content")
            offset = body.casefold().find(query.casefold())
            row["excerpt"] = body[max(0, offset - 100):offset + len(query) + 130]
    return result


def lean_checks() -> str:
    """Emit independent, non-executable declaration checks for the Lean compiler."""
    names = sorted({n for item in claims() for n in item["lean"]})
    root = HERE.parent
    modules = sorted(".".join(p.relative_to(root).with_suffix("").parts) for p in
                     (root / "QM").rglob("*.lean"))
    if not modules or not all(re.fullmatch(r"QM(?:\.[\w']+)+", n) for n in [*modules, *names]):
        raise ValueError("missing modules or invalid Lean module or declaration name")
    lines = [f"import {module}" for module in modules] + [""]
    lines += [f"#check {name}\n#print axioms {name}" for name in names]
    return "\n".join(lines)


def check(con: sqlite3.Connection, require_links: bool = False, require_mirror: bool = False) -> dict:
    if con.execute("PRAGMA quick_check").fetchall()[0][0] != "ok":
        raise ValueError("SQLite quick_check failed")
    if con.execute("PRAGMA foreign_key_check").fetchone():
        raise ValueError("orphaned literature row")
    if con.execute("""SELECT 1 FROM bulk_members b LEFT JOIN documents d ON b.source=d.source
                      WHERE status='indexed' AND
                      (d.source IS NULL OR b.document_sha256 IS NOT d.sha256 OR b.paper IS NOT d.paper)
                      LIMIT 1""").fetchone():
        raise ValueError("stale bulk receipt, resume the corresponding archive")
    items = claims()
    statuses = claim_links(con)
    if len(statuses) != len(items):
        raise ValueError("duplicate claim ID")
    lean_checks()
    links()
    for entry in items:
        if not entry["statement"] or not entry["hypotheses"] or not entry["lean"]:
            raise ValueError(f"missing claim fields: {entry['id']}")
        if "locators" not in entry and not (0 < entry["lines"][0] <= entry["lines"][1]):
            raise ValueError(f"invalid source line range: {entry['id']}")
        if not re.fullmatch(r"[a-f0-9]{64}", entry["sha256"]):
            raise ValueError(f"invalid source locator: {entry['id']}")
    if require_links and any(value != "located" for value in statuses.values()):
        raise ValueError(f"unresolved claim locators: {statuses}")
    expected = {f.url: f.checksum for f in read_manifest()}
    seen = {r[0]: r[1] for r in con.execute(
        "SELECT locator,sha256 FROM batches WHERE label IN ('geiger','arxivdb')")}
    if bad := [url for url, digest in seen.items() if expected.get(url) != digest]:
        raise ValueError(f"unexpected mirror input: {bad[0]}")
    if require_mirror and seen != expected:
        raise ValueError(f"indexed {len(seen)}/{len(expected)} mirror shards")
    return {"integrity": "ok", "mirror_files": len(seen),
            "mirror_files_expected": len(expected), "claim_locators": statuses}
