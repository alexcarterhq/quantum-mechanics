"""Cross-check live arXiv metadata independently of the two offline archives."""
from __future__ import annotations

import argparse
import json
import re
import sqlite3
import unicodedata
from collections import Counter
from contextlib import closing
from datetime import date, datetime
from pathlib import Path

from literature.catalog import DEFAULT_DB, normalize_id
from literature.report import report
from . import (archives, collections, journal, july, labs, manuscripts, manybody, preprints, proofs, publisher,
               reformatted, rendered, research, stamped)

HERE = Path(__file__).parent

# Every source family represented by a group in this report has a real target.
# Individual reading editions have their own source headings.
SOURCE_SECTIONS = {
    rendered.KEY: "[rendering](#archived-renderings)",
    stamped.KEY: "[PDF](#independent-pdf-editions)",
    collections.KEY: "[collection](#topical-collections)",
    publisher.KEY: "[publisher](#publisher-source-archives)",
    labs.KEY: "[public PDF](#laboratory-and-control-papers)",
    journal.KEY: "[journal](#published-journal-editions)",
    archives.KEY: "[archive](#additional-archived-manuscripts)",
    proofs.KEY: "[author TeX](#author-tex-from-the-proof-archive)",
    manybody.KEY: "[many-body](#many-body-articles)",
    research.KEY: "[research](#research-datasets)",
    preprints.KEY: "[preprint](#archived-preprints)",
    july.KEY: "[July 2023](#july-2023-manuscript-sources)",
}


def source_link(source: str) -> str:
    if source.startswith(reformatted.KEY):
        return f"[TeX]({reformatted.URL}/{source.removeprefix(reformatted.KEY)})"
    family, slash, _ = source.partition("/")
    prefix = family + slash
    return SOURCE_SECTIONS.get(prefix, f"[{source}](#source-{source})")


def title_key(title: str) -> str:
    """Compare titles up to typography, including TeX umlauts in older metadata."""
    title = re.sub(r'\\"(?:\{([a-zA-Z])\}|([a-zA-Z]))',
                   lambda m: (m[1] or m[2]) + "\u0308", title)
    return unicodedata.normalize("NFC", " ".join(title.casefold().split()))


def load_sample(path: Path = HERE / "arxiv.json") -> dict:
    """Flatten the initial sample and dated additions without redating old observations."""
    data = json.loads(path.read_text(encoding="utf-8"))
    ids = set()
    papers = []
    batches = [data, *data.pop("additional_observations", [])]
    for batch in batches:
        observed = date.fromisoformat(batch["observed"])
        selection = batch.get("selection", "Initial sample").strip()
        if not batch["papers"] or not selection:
            raise ValueError("empty live sample or selection")
        for p in batch["papers"]:
            ident, version = normalize_id(p["id"])
            if not version or ident in ids:
                raise ValueError(f"expected unique versioned identifiers, got {p['id']}")
            if (not title_key(p["title"]) or not isinstance(p["authors"], list) or not p["authors"]
                    or not all(isinstance(a, str) and a.strip() for a in p["authors"])):
                raise ValueError(f"incomplete record for {ident}")
            published = datetime.fromisoformat(p["published"].replace("Z", "+00:00"))
            if published.date() > observed:
                raise ValueError(f"publication after observation for {ident}")
            papers.append(dict(p, observed=observed.isoformat(), selection=selection))
            ids.add(ident)
    negative = set()
    for lookup in data.get("missing_citation_checks", []):
        date.fromisoformat(lookup["observed"])
        printed, version = normalize_id(lookup["requested"])
        if (version or printed in ids or printed in negative or lookup["proposed_id"] not in ids
                or lookup["status"] != "error" or lookup["message"] != "Paper not found"):
            raise ValueError(f"inconsistent citation check for {printed}")
        negative.add(printed)
    data["papers"] = papers
    return data


def crosscheck(con: sqlite3.Connection, sample: dict) -> list[dict]:
    rows = []
    for p in sample["papers"]:
        ident, version = normalize_id(p["id"])
        q = con.execute("SELECT title,version,deleted FROM papers WHERE id=?", (ident,)).fetchone()
        sources = [r[0] for r in con.execute(
            "SELECT source FROM documents WHERE paper=? ORDER BY source", (ident,))]
        status = ("missing" if q is None else "deleted" if q[2] else
                  "match" if title_key(q[0]) == title_key(p["title"]) else "title differs")
        rows.append(dict(id=ident, api_version=version, title=p["title"],
                         observed=p.get("observed", sample["observed"]),
                         selection=p.get("selection", "Initial sample"),
                         mirror_title=q[0] if q else None,
                         mirror_version=q[1] if q else None, status=status, sources=sources))
    return rows


def observations(rows: list[dict]) -> list[dict]:
    """Count distinct article checks per API observation, apart from version differences."""
    counts = {}
    for r in rows:
        key = r["observed"], r["selection"]
        item = counts.setdefault(key, dict(observed=key[0], selection=key[1], checked=0,
                                           matched=0, with_text=0, known_versions=0,
                                           version_differences=0))
        item["checked"] += 1
        item["matched"] += r["status"] == "match"
        item["with_text"] += bool(r["sources"])
        item["known_versions"] += bool(r["mirror_version"])
        item["version_differences"] += bool(
            r["mirror_version"] and r["api_version"] != r["mirror_version"])
    return list(counts.values())


def safe_cell(value: str) -> str:
    return re.sub(r'([\\|*_\[\]<>$])', r'\\\1', " ".join(value.split()))


def check_editions(con: sqlite3.Connection, entries: list[dict]) -> list[dict]:
    """Verify the identity of each parsed edition and of its linked paper, if any."""
    issues = []
    for entry in entries:
        key = entry["source"]
        row = con.execute(
            """SELECT d.revision,d.sha256,d.paper,p.title,p.deleted
               FROM documents d LEFT JOIN papers p ON p.id=d.paper WHERE d.source=?""",
            (key,)).fetchone()
        if row is None:
            reason = "source missing"
        elif (row[0], row[1], row[2]) != (entry["revision"], entry["sha256"], entry.get("arxiv")):
            reason = "unexpected revision, digest or arXiv identifier"
        elif row[2] and (not row[3] or row[4]):
            reason = "paper absent from active index"
        elif row[2] and title_key(row[3]) != title_key(entry["title"]):
            reason = "title differs"
        else:
            continue
        issues.append({"source": key, "reason": reason})
    return issues


def gap_evidence() -> dict:
    inventory = json.loads((HERE.parent / "literature" / "inventory.json").read_text(encoding="utf-8"))
    data = json.loads((HERE / "gaps.json").read_text(encoding="utf-8"))
    lookups = data["lookups"]
    if inventory["missing_numeric_months_between_endpoints"] or (
            inventory["unused_numeric_slots"] != len(lookups)
            or inventory["slot_examples"] != [p["id"] for p in lookups]
            or any(p["status"] != "error" or p["message"] != "Paper not found" for p in lookups)):
        raise ValueError("gap lookup evidence disagrees with the numbered inventory")
    return dict(data, months=inventory["numeric_months"], gaps=len(lookups))


def markdown(con: sqlite3.Connection, sample: dict, rows: list[dict]) -> str:
    summary = report(con)
    meta, texts = summary["metadata"], summary["text"]
    quant_text = con.execute("""SELECT count(*) FROM papers WHERE reason='quant-ph'
        AND deleted=0 AND id IN (SELECT paper FROM documents)""").fetchone()[0]
    matched = sum(r["status"] == "match" for r in rows)
    out = [
        "# arXiv coverage and independent checks", "",
        f"Of {len(rows)} selected native records from {sample['via']}, "
        f"**{matched} matched** an indexed identifier and title. The selection is topical. "
        "It cannot establish the completeness of the archives.", "",
        "| Observed (UTC) | Selection | Checked | Matched | With local text | "
        "Known mirror versions | Version differences |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for batch in observations(rows):
        out.append(f"| {batch['observed']} | {safe_cell(batch['selection'])} | {batch['checked']} | "
                   f"{batch['matched']} | {batch['with_text']} | {batch['known_versions']} | "
                   f"{batch['version_differences']} |")
    if negative := sample.get("missing_citation_checks"):
        out += [
            "", "Separate ID lookups for these [printed citations](Citations.md) returned "
            "“Paper not found”. They are excluded from the record totals. A successful lookup "
            "of a proposed article checks its metadata only. The context in the citing work "
            "is needed to identify a possible correction.", "",
            "| Observed (UTC) | Printed ID | Proposed article checked separately |",
            "| --- | --- | --- |",
        ]
        for lookup in negative:
            proposal = lookup["proposed_id"]
            out.append(f"| {lookup['observed']} | `{lookup['requested']}` | "
                       f"[{proposal}](https://arxiv.org/abs/{proposal}) |")
    out += [
        "", "Dates refer to metadata retrieval. Text availability is measured in the local replay. "
        "A native PDF link alone does not count as parsed text. Unknown mirror versions are excluded "
        "from the count of version differences.", "",
        "## Local index", "",
        "| Collection | Count |", "| --- | ---: |",
        f"| Distinct active arXiv identifiers | {meta['unique_articles']:,} |",
        f"| With a quant-ph category, including cross-lists | {meta['quant_ph']:,} |",
        f"| Other categories matched by topical keywords | {meta['other_categories_keyword']:,} |",
        f"| Additional linked records | {meta['additional_linked']:,} |",
        f"| Candidates for reading | {meta['selected']:,} |",
        f"| Indexed papers with a locally parsed source | {meta['indexed_with_text']:,} |",
        f"| Of those papers, with a quant-ph category | {quant_text:,} |",
        f"| Candidates without local text | {meta['selected_without_text']:,} |",
        f"| Files parsed across all source editions | {texts['files']:,} |",
        f"| Passages extracted | {texts['passages']:,} |",
        f"| Distinct arXiv citations found in those passages | {texts['unique_arxiv_citations']:,} |",
        f"| Distinct IDs still unresolved as printed | {texts['unresolved_arxiv_citations']:,} |",
        "",
        "The category and keyword scan covers metadata. Source parsing records text with "
        "page, HTML fragment or line locators. Each link to a theorem requires a separate review.", "",
        "See the [topic breakdown](../literature/Topics.md), [citation review](Citations.md) "
        "and [textbook concordance](Classics.md). Each article counts once in the totals, "
        "even when several editions are available.", "",
        "| Metadata source | Observation dates | Files or pages | Input rows | Retained rows |",
        "| --- | --- | ---: | ---: | ---: |",
    ]
    for b in meta["batches"]:
        out.append(f"| {safe_cell(b['label'])} | {b['first_date']} to {b['last_date']} | "
                   f"{b['files_or_pages']} | {b['input_rows']:,} | {b['retained_rows']:,} |")
    checked = gap_evidence()
    out += [
        "", f"The [identifier inventory](../literature/inventory.json) covers all {checked['months']} "
        "numbered months between April 2007 and December 2026. The December snapshot is partial. "
        f"All {checked['gaps']} interior slots absent from this snapshot returned "
        f"“Paper not found” via {checked['via']} on {checked['observed']} "
        "([responses](../sources/gaps.json)). Those responses do not establish why a slot is empty. "
        "The scan cannot detect an omitted tail or prove coverage of the earlier archive-specific IDs.",
        "", "## Native records and mirrors", "",
        "The comparison uses the identifier without its version suffix and ignores title case, "
        "Unicode composition, TeX umlauts and whitespace. Version information is shown separately. "
        "A dash denotes an unavailable field. A manuscript link refers to a specific repository "
        "revision, which can differ from the version on arXiv.", "",
        "| Observed (UTC) | Live record | Title | Mirror result | Mirror version | Parsed sources |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for r in rows:
        ident = r["id"] + r["api_version"]
        links = ", ".join(source_link(s) for s in r["sources"]) or "–"
        out.append(f"| {r['observed']} | [{ident}](https://arxiv.org/abs/{ident}) | {safe_cell(r['title'])} | "
                   f"{r['status']} | {r['mirror_version'] or '–'} | {links} |")
        if r["status"] == "title differs":
            out.append(f"| | | Mirror title — {safe_cell(r['mirror_title'])} | | | |")
    parsed = [doc for doc in texts["documents"] if doc["source"].startswith(rendered.KEY)]
    if parsed:
        manifest = rendered.read_manifest(include_skipped=True)
        kinds = Counter(r["identity"] for entries in manifest.values() for r in entries)
        formats = dict(con.execute(
            "SELECT format,count(*) FROM files WHERE source GLOB 'rendered/*' GROUP BY format"))
        out += [
            "", "## Archived renderings", "",
            f"The [research collection]({rendered.FOLDER}) contributed {len(parsed):,} distinct "
            f"articles, {formats.get('html', 0):,} HTML renderings and {formats.get('pdf', 0):,} PDFs. "
            "An article can occur in both formats, sometimes in different versions. The "
            "[inventory](../sources/articles.tsv) records each file digest, the version where known "
            "and the evidence used for its identity.", "",
            f"Across the pinned inventory, {kinds['html']:,} article headers and {kinds['stamp']:,} "
            f"PDF stamps identify their records. {kinds['title']:,} PDFs match the title on page one "
            f"and {kinds['translated-title']:,} matches a title on a later page. "
            f"The parser skipped {kinds['abstract']:,} abstract page, "
            f"{kinds['proceedings-index']:,} proceedings index, "
            f"{kinds['conversion-failed']:,} failed HTML conversions and "
            f"{kinds['unconfirmed']:,} PDF without a confirmed identity.", "",
            "Parsed text can retain typesetting errors, incomplete equations and extraction artifacts. "
            "The article count records successful extraction. It does not imply a review of every "
            "claim, a complete transcription or permission to redistribute the text.", "",
        ]
    reform = [d for d in texts["documents"] if d["source"].startswith(reformatted.KEY)]
    if reform:
        inv = reformatted.read_manifest(include_unverified=True)
        skipped = sum(not e["match"] for e in inv)
        overrides = sum(len(e["encodings"]) for e in inv if e["match"])
        abstracts = sum(e.get("evidence") == "abstract" for e in inv)
        out += [
            "## Reformatted TeX", "",
            f"The [TeX collection]({reformatted.URL}) contributed {len(reform):,} folders covering "
            f"{len({d['paper'] for d in reform}):,} distinct papers. Each identifier resolves in the "
            f"index. In {abstracts:,} folders at least 200 consecutive normalized characters of the "
            "indexed abstract matched a manuscript opening. The other included folders have a title "
            "match. Versions and filenames may differ from those on arXiv. Matching evidence "
            "cannot establish that the source contains every section.", "",
            f"The [inventory](../sources/tex.jsonl) lists {skipped:,} folders without "
            f"either match and records {overrides:,} file-specific encoding choices among the "
            "matched folders. Those decodings are inferences. Check the original bytes for ambiguous "
            "characters. Each digest covers the raw TeX and bibliography files before decoding.", "",
        ]
    pdfs = [d for d in texts["documents"] if d["source"].startswith(stamped.KEY)]
    if pdfs:
        inventory = stamped.read_manifest(include_skipped=True)
        evidence = Counter(e["identity"] for e in inventory)
        excluded = sum(evidence[k] for k in evidence if k not in stamped.ACCEPTED)
        duplicates = len(inventory) - len(stamped.read_manifest()) - excluded
        without_tex = {d["paper"] for d in pdfs} - {d["paper"] for d in reform}
        out += [
            "## Independent PDF editions", "",
            f"Of {len(inventory):,} candidate PDFs in the same collection, "
            f"{evidence['stamp']:,} have a matching dated arXiv version stamp, "
            f"{evidence['legacy-id']:,} have an explicit legacy identifier, "
            f"{evidence['title']:,} match the normalized title on the first page, "
            f"{evidence['abstract']:,} match at least 200 normalized characters of the abstract "
            f"and {evidence['title-author']:,} match a shortened lecture title and its sole author. "
            f"The [PDF inventory](../sources/pdf.tsv) retains all filenames. "
            f"{duplicates:,} byte-identical copies were counted once and {excluded:,} "
            "files lacked sufficient evidence.", "",
            f"The catalog holds {len(pdfs):,} of these PDF editions, including "
            f"{len(without_tex):,} identifiers absent from the accepted TeX set. A PDF's first "
            "page supports only that file's identity. An arXiv stamp can refer to an earlier "
            "version with another title. PDF extraction uses Poppler and preserves page numbers. "
            "Check equations against the typeset edition before using them.", "",
        ]
    collected = [d for d in texts["documents"] if d["source"].startswith(collections.KEY)]
    if collected:
        kinds = Counter(r["identity"] for r in collections.read_manifest())
        out += [
            "## Topical collections", "",
            f"The [collection manifests](../sources/collections.tsv) identify {len(collected):,} "
            f"papers from [topical reading lists](Collections.md). {kinds['stamp']:,} PDFs carry "
            f"dated version stamps, {kinds['abstract']:,} have matching abstracts and "
            f"{kinds['title-author']:,} have matching titles and authors. Only a dated stamp "
            "supports a version-specific link.", "",
        ]
    papers = [d for d in texts["documents"] if d["source"].startswith(publisher.KEY)]
    if papers:
        labelled = sum(bool(r["version"]) for r in publisher.read_manifest())
        out += [
            "## Publisher source archives", "",
            f"[Quantum's public test resources](Publisher.md) add {len(papers):,} papers. "
            f"{labelled} filenames specify a version. Both the compressed file and its selected "
            "TeX and bibliography members have pinned digests. A publisher filename is the "
            "basis for these version labels. The first-page stamp check applies to PDFs only.", "",
        ]
    lab_docs = [d for d in texts["documents"] if d["source"].startswith(labs.KEY)]
    if lab_docs:
        keys = {d["paper"] for d in lab_docs}
        evidence = [r for r in labs.read_manifest() if r["id"] in keys]
        out += [
            "## Laboratory and control papers", "",
            f"The [additional collections](Labs.md) provide {len(lab_docs):,} PDF editions. "
            f"Research groups host {sum(labs.is_lab(r) for r in evidence):,} and a "
            f"quantum control bibliography supplies {sum(not labs.is_lab(r) for r in evidence):,}. "
            "Each first page contains the indexed title. "
            f"{sum(r['identity'] == 'stamp' for r in evidence):,} carry a dated arXiv stamp, "
            f"and {sum(bool(r['doi']) for r in evidence):,} print an identified DOI. "
            "The [file inventory](../sources/labs.tsv) records which evidence is available. "
            "Only the stamped PDFs are eligible for direct arXiv PDF requests.", "",
        ]
    publications = [d for d in texts["documents"] if d["source"].startswith(journal.KEY)]
    if publications:
        ids = {d["paper"] for d in publications}
        kinds = Counter(r["identity"] for r in journal.read_manifest() if r["id"] in ids)
        other_ids = {d["paper"] for d in texts["documents"] if not d["source"].startswith(journal.KEY)}
        out += [
            "## Published journal editions", "",
            f"The [Scientific Reports inventory](../sources/journal.tsv) contributes "
            f"{len(publications):,} journal articles. Of these, {len(ids - other_ids):,} "
            "have no other local edition. Each PDF prints the expected DOI. "
            f"{kinds['title-abstract']:,} match the indexed title and at least 200 consecutive "
            f"normalized characters of the abstract. {kinds['title-authors']:,} match the title "
            "and at least two distinct author surnames or the full name of the sole author. "
            f"The remaining {kinds['abstract-authors']:,} pass the abstract test and include "
            "at least two distinct surnames and three title words in the first 800 characters. "
            "This last group includes changed titles. All bibliographic matches may need review. "
            "Page numbers refer to the published PDF. The reader excludes these editions "
            "when given a versioned arXiv ID or a direct arXiv PDF or HTML URL.", "",
        ]
    archived = [d for d in texts["documents"] if d["source"].startswith(archives.KEY)]
    if archived:
        ids = {d["paper"] for d in archived}
        inventory = [r for r in archives.read_manifest() if r["id"] in ids]
        kinds = Counter(r["format"] for r in inventory)
        versions = sum(bool(r["version"]) for r in inventory)
        out += [
            "## Additional archived manuscripts", "",
            f"The [file inventory](../sources/archives.jsonl) covers {len(ids):,} additional "
            f"identifiers. It includes {kinds['tex']:,} TeX sources and {kinds['pdf']:,} "
            f"PDFs, of which {versions:,} carry dated arXiv revision stamps. "
            f"The {kinds['typ']:,} derived Typst transcriptions are indexed as plain text for "
            "discovery. Verify their formulas against the originals. See the "
            "[evidence and limitations](Archives.md).", "",
        ]
    proof_docs = [d for d in texts["documents"] if d["source"].startswith(proofs.KEY)]
    if proof_docs:
        ids = {d["paper"] for d in proof_docs}
        kinds = Counter(r["identity"] for r in proofs.read_manifest() if r["id"] in ids)
        out += [
            "## Author TeX from the proof archive", "",
            f"The [manifest](../sources/proofs.tsv) identifies {len(ids):,} papers with "
            "concatenated TeX retained by an independent proof archive. Its provenance record "
            "and per-article attribution notice identify the source version and CC BY 4.0 terms. "
            f"{kinds['title-author']:,} openings match the indexed title and an author, "
            f"and {kinds['abstract']:,} match a long extract of the abstract. "
            "Only the manuscript is indexed. See [the checks and limits](Proofs.md).", "",
        ]
    many_docs = [d for d in texts["documents"] if d["source"].startswith(manybody.KEY)]
    if many_docs:
        ids = {d["paper"] for d in many_docs}
        inventory = [r for r in manybody.read_manifest() if r["id"] in ids]
        html_count = sum(r["file"].endswith(".html") for r in inventory)
        marked = sum(bool(r["glyphs"]) for r in inventory)
        versions = sum(bool(r["version"]) for r in inventory)
        out += [
            "## Many-body articles", "",
            f"The [manifest](../sources/manybody.tsv) links {len(ids):,} papers from an independent "
            f"many-body benchmark archive. {html_count:,} LaTeXML renderings use HTML fragments. "
            f"{len(inventory) - html_count:,} PDF text extractions use file lines. "
            f"{marked:,} extractions explicitly mark nonprinting glyphs. "
            f"{versions:,} editions have a version from their headers or dated extracted stamps. "
            "Verify formulas against the original article. See [the evidence and limits](ManyBody.md).", "",
        ]
    research_docs = [d for d in texts["documents"] if d["source"].startswith(research.KEY)]
    if research_docs:
        ids = {d["paper"] for d in research_docs}
        inventory = [r for r in research.read_manifest() if r["id"] in ids]
        html_count = sum(r["file"].endswith(".html") for r in inventory)
        versions = sum(bool(r["version"]) for r in inventory)
        out += [
            "## Research datasets", "",
            f"The [manifest](../sources/research.tsv) identifies {len(inventory):,} papers "
            f"from independent research archives. {html_count:,} have unversioned LaTeXML "
            f"renderings and {len(inventory) - html_count:,} have extracted text. "
            f"{versions:,} extractions retain a dated first-page version stamp. "
            "Verify formulas against the original article. See the [evidence and rights](Research.md).",
            "",
        ]
    preprint_docs = [d for d in texts["documents"] if d["source"].startswith(preprints.KEY)]
    if preprint_docs:
        ids = {d["paper"] for d in preprint_docs}
        inventory = [r for r in preprints.read_manifest() if r["id"] in ids]
        pdf_count = sum(r["file"].endswith(".pdf") for r in inventory)
        dated_texts = sum(bool(r["version"]) for r in inventory) - pdf_count
        out += [
            "## Archived preprints", "",
            f"The [manifest](../sources/preprints.tsv) covers {len(inventory):,} papers. "
            f"The {pdf_count:,} PDFs have individual license records and first-page stamps. "
            f"{len(inventory) - pdf_count:,} papers have extracted text, including {dated_texts:,} "
            "with dated version evidence. Check formulas against the original articles. "
            "See [the sources and limitations](Preprints.md).", "",
        ]
    july_docs = [d for d in texts["documents"] if d["source"].startswith(july.KEY)]
    if july_docs:
        ids = {d["paper"] for d in july_docs}
        inventory = [r for r in july.read_manifest() if r["id"] in ids]
        kinds = Counter(r["identity"] for r in inventory)
        out += [
            "## July 2023 manuscript sources", "",
            f"The [manifest](../sources/july.jsonl) identifies {len(inventory):,} papers. "
            "The archived metadata and local mirror agree on title and author. "
            f"{kinds['title-author']:,} TeX openings also match the title and an author, "
            f"and {kinds['abstract']:,} match a long extract of the abstract. "
            "Archive directory labels do not establish arXiv revisions. "
            "See [the source checks and limits](July.md).", "",
        ]
    out += ["## Author and book editions", ""]
    for doc in texts["documents"]:
        if doc["source"].startswith((reformatted.KEY, *SOURCE_SECTIONS)):
            continue
        title, url = con.execute("SELECT title,url FROM documents WHERE source=?",
                                 (doc["source"],)).fetchone()
        arxiv = doc["paper"]
        link = f" · [arXiv {arxiv}](https://arxiv.org/abs/{arxiv})" if arxiv else ""
        out += [f"### Source {doc['source']}", "",
                f"[{safe_cell(title)}]({url}){link}", "",
                f"Parsed {doc['files']:,} {'file' if doc['files'] == 1 else 'files'} "
                f"into {doc['passages']:,} passages. "
                f"The source digest is `{doc['sha256']}`.", ""]
    out += ["## Reproduction", "",
            "See [the acquisition and integrity checks](../literature/README.md) and "
            "[the passage-to-theorem map](../literature/Claims.md). "
            "Run `python3 -m sources --fetch` to obtain the [pinned reading editions]"
            "(../sources/reading.json) and `python3 -m sources.rendered --fetch` for the article "
            "renderings. Run `python3 -m sources.reformatted --fetch` for the TeX collection "
            "and `python3 -m sources.stamped --fetch` for the independently verified PDFs. "
            "Use `python3 -m sources.collections --fetch` for the topical reading lists and "
            "`python3 -m sources.journal --fetch` for the journal editions. "
            "Run `python3 -m sources.publisher --fetch` for Quantum’s TeX sources, "
            "`python3 -m sources.labs --fetch` for laboratory and quantum control PDFs, "
            "`python3 -m sources.archives --fetch` for the other archived sources, "
            "`python3 -m sources.proofs --fetch` for the concatenated TeX, "
            "`python3 -m sources.manybody --fetch` for the many-body papers, "
            "`python3 -m sources.research --fetch` for the other research datasets, "
            "`python3 -m sources.preprints --fetch` for the archived preprints, "
            "`python3 -m sources.july --fetch` for July 2023 TeX sources and "
            "`python3 -m sources.verify --markdown docs/Arxiv.md` "
            "to compare the resulting index with [the native sample](../sources/arxiv.json).", ""]
    return "\n".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--sample", type=Path, default=HERE / "arxiv.json")
    parser.add_argument("--metadata-only", action="store_true", help="skip edition checks")
    parser.add_argument("--without-proofs", action="store_true",
                        help="check the earlier replay without the proof archive")
    parser.add_argument("--without-manybody", action="store_true",
                        help="skip the additional many-body renderings")
    parser.add_argument("--without-research", action="store_true",
                        help="skip the additional research datasets")
    parser.add_argument("--without-preprints", action="store_true",
                        help="skip the archived physics preprints")
    parser.add_argument("--without-july", action="store_true",
                        help="skip the July 2023 TeX manuscripts")
    parser.add_argument("--markdown", type=Path)
    args = parser.parse_args()
    sample = load_sample(args.sample)
    gaps = gap_evidence()
    with closing(sqlite3.connect(args.db.resolve().as_uri() + "?mode=ro", uri=True)) as con:
        con.row_factory = sqlite3.Row
        con.execute("BEGIN")
        rows = crosscheck(con, sample)
        editions = [] if args.metadata_only else json.loads(
            (HERE / "reading.json").read_text(encoding="utf-8"))
        problems = check_editions(con, editions)
        articles = {} if args.metadata_only else rendered.read_manifest()
        incomplete = [ident for ident, entries in articles.items()
                      if not rendered.installed(con, ident, entries) or not con.execute(
                          "SELECT 1 FROM papers WHERE id=? AND deleted=0", (ident,)).fetchone()]
        reform = [] if args.metadata_only else reformatted.read_manifest()
        tex_issues = [r["folder"] for r in reform if not reformatted.installed(con, r)
                      or not con.execute("SELECT 1 FROM papers WHERE id=? AND deleted=0",
                                         (r["id"],)).fetchone()]
        pdfs = [] if args.metadata_only else stamped.read_manifest()
        pdf_issues = [r["folder"] for r in pdfs if not stamped.installed(con, r)
                      or not con.execute("SELECT 1 FROM papers WHERE id=? AND deleted=0",
                                         (r["id"],)).fetchone()]
        collected = [] if args.metadata_only else collections.read_manifest()
        collection_issues = [r["id"] for r in collected if not collections.installed(con, r)
                             or not con.execute(
                                 "SELECT 1 FROM papers WHERE id=? AND deleted=0", (r["id"],)).fetchone()]
        publications = [] if args.metadata_only else journal.read_manifest()
        journal_issues = [r["id"] for r in publications if not journal.installed(con, r)]
        pub = [] if args.metadata_only else publisher.read_manifest()
        publisher_issues = [r["id"] for r in pub if not publisher.installed(con, r)]
        hosted = [] if args.metadata_only else labs.read_manifest()
        lab_issues = [r["id"] for r in hosted if not labs.installed(con, r)]
        archive_rows = [] if args.metadata_only else archives.read_manifest()
        archive_issues = [r["id"] for r in archive_rows if not archives.installed(con, r)]
        proof_rows = [] if args.metadata_only or args.without_proofs else proofs.read_manifest()
        proof_issues = [r["id"] for r in proof_rows if not proofs.installed(con, r)]
        many_rows = [] if args.metadata_only or args.without_manybody else manybody.read_manifest()
        many_issues = [r["id"] for r in many_rows if not manybody.installed(con, r)]
        research_rows = [] if args.metadata_only or args.without_research else research.read_manifest()
        research_issues = [r["id"] for r in research_rows if not research.installed(con, r)]
        preprint_rows = [] if args.metadata_only or args.without_preprints else preprints.read_manifest()
        preprint_issues = [r["id"] for r in preprint_rows if not preprints.installed(con, r)]
        july_rows = [] if args.metadata_only or args.without_july else july.read_manifest()
        july_issues = [r["id"] for r in july_rows if not july.installed(con, r)]
        members = {} if args.metadata_only else manuscripts.read_manifest(
            include_proofs=not args.without_proofs, include_july=not args.without_july)
        member_issues = [
            key for key, entries in members.items()
            if sorted((r["file"], r["sha256"]) for r in entries) != [
                tuple(r) for r in con.execute(
                    "SELECT path,sha256 FROM files WHERE source=? ORDER BY path", (key,))]
        ]
        if args.markdown:
            args.markdown.write_text(markdown(con, sample, rows), encoding="utf-8")
    issues = [r for r in rows if r["status"] != "match"]
    print(json.dumps({"checked": len(rows), "matches": len(rows) - len(issues),
                      "observations": observations(rows),
                      "missing_citation_checks": sample.get("missing_citation_checks", []),
                      "issues": issues, "editions_checked": len(editions),
                      "edition_issues": problems, "numbered_gaps_checked": gaps["gaps"],
                      "rendered_articles": len(articles), "rendered_issues": incomplete,
                      "reformatted_folders": len(reform), "reformatted_issues": tex_issues,
                      "pdf_editions": len(pdfs), "pdf_issues": pdf_issues,
                      "collection_editions": len(collected), "collection_issues": collection_issues,
                      "journal_editions": len(publications), "journal_issues": journal_issues,
                      "publisher_editions": len(pub), "publisher_issues": publisher_issues,
                      "lab_editions": len(hosted), "lab_issues": lab_issues,
                      "archived_editions": len(archive_rows), "archive_issues": archive_issues,
                      "proof_editions": len(proof_rows), "proof_issues": proof_issues,
                      "manybody_editions": len(many_rows), "manybody_issues": many_issues,
                      "research_editions": len(research_rows), "research_issues": research_issues,
                      "preprint_editions": len(preprint_rows), "preprint_issues": preprint_issues,
                      "july_editions": len(july_rows), "july_issues": july_issues,
                      "manuscript_files": sum(map(len, members.values())), "file_issues": member_issues},
                     indent=2, ensure_ascii=False))
    return int(bool(issues or problems or incomplete or tex_issues or pdf_issues
                    or collection_issues or journal_issues or publisher_issues or lab_issues
                    or archive_issues or proof_issues or many_issues or research_issues
                    or preprint_issues or july_issues or member_issues))


if __name__ == "__main__":
    raise SystemExit(main())
