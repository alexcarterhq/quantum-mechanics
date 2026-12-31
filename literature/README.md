# Find a source and check its Lean proof

[Look up one paper](Lookup.md) without building the database. If you already
have a local copy of the collection, [search the text](#ranked-offline-search)
for a passage and see which reviewed claims cite it.

| Record | What it tells you |
| --- | --- |
| [Metadata](../docs/Arxiv.md) | The catalog has a title and bibliographic record for the paper. |
| [Reading candidate](Topics.md) | The paper matches a topic or has a citation or document link. |
| Parsed edition | The catalog has the text, passage locations and file hashes for a particular version. |
| [Reviewed claim](Claims.md) | A reviewer linked a passage to named Lean declarations and recorded the assumptions. |

Use [the claim checks](#checking-the-claims) to verify a source reference
and run Lean. Compare the assumptions with the text yourself. The sign of
a field, the domain of an operator or a zero probability can change the
prediction.

## Try the offline sample

Run the commands in the repository root with Python 3.11 or later and
SQLite. The tools use the Python standard library. Install Poppler's
`pdftotext` to extract text from PDFs and Git to fetch the sources.

```sh
python3 -m unittest discover -s literature/tests -v
python3 -m literature --db literature/.cache/sample.sqlite import literature/sample.jsonl \
  --source sample --as-of 2026-12-27
python3 -m literature --db literature/.cache/sample.sqlite search metrology --selected
python3 -m literature --db literature/.cache/sample.sqlite report
```

The [sample](sample.jsonl) has five ArxivDB records. We replaced the
abstracts with short examples for testing. Three papers have the `quant-ph`
category. A fourth matches a topic in another category. The fifth falls
outside the reading queue. The tests use temporary databases, simulated
metadata responses and synthetic PDFs and archives.

## Reproduce the indexed collection

Allow at least 6 GiB for the metadata cache and working database.
Rebuilding the full collection takes about 14 GiB of working space.
The optional search indexes need additional space.

The default database is `literature/.cache/quantum.sqlite`. To use another
database, put `--db PATH` before the subcommand. If a download stops, run
`python3 -m literature mirror` again. The command skips files with completed
receipts. Use `mirror --offline` to process files you already have.

```sh
python3 -m literature mirror
python3 -m sources --fetch
python3 -m sources.rendered --fetch
python3 -m sources.reformatted --fetch
python3 -m sources.stamped --fetch
python3 -m sources.collections --fetch
python3 -m sources.publisher --fetch
python3 -m sources.labs --fetch
python3 -m sources.journal --fetch
python3 -m sources.archives --fetch
python3 -m sources.proofs --fetch
python3 -m sources.manybody --fetch
python3 -m sources.research --fetch
python3 -m sources.preprints --fetch
python3 -m sources.july --fetch
python3 -m literature normalize-citations
python3 -m sources.digests --check
python3 -m literature check --require-mirror --require-links
python3 -m literature report
python3 -m literature inventory
python3 -m sources.verify
```

### What the import checks

The catalog contains 3,322,331 distinct arXiv identifiers. Of those,
194,871 have a `quant-ph` category. The titles and identifiers match all
150 [arXiv records](../sources/arxiv.json) in a sample we retrieved through
Sider Scholar. The [identifier audit](../docs/Arxiv.md) explains the limits
of this comparison and lists 14 gaps in the numeric identifiers.

Two independent imports produced identical [row digests](../sources/digests.json).

| What we counted | Total |
| --- | ---: |
| Reading candidates | 291,147 |
| Candidates with local text | 6,229 |
| Candidates without local text | 284,918 |
| Editions, including multiple versions and 35 book or lecture sources | 6,978 |
| Files | 8,741 |
| Passages | 1,940,470 |
| Citation rows | 41,313 |
| Distinct arXiv identifiers in citations | 21,542 |
| Identifiers that did not resolve as printed | 40 |

The [citation review](../docs/Citations.md) lists proposed corrections.
The counts above use the citations as printed.

### Books and papers

The [historical editions](../docs/Historical.md), [lecture guide](../docs/Notes.md)
and [book guide](../docs/Books.md)
give chapter keys, line references and Lean comparisons. The book parser
preserves MathML and source IDs in OpenStax CNXML. The reStructuredText
reader retains displayed mathematics from Čertík's reference. For local
files, use `python3 -m literature parse` with `--format cnxml` or
`--format rst`. Run `python3 -m literature parse --help` for the required
edition fields. Neither reader executes embedded directives.

The inputs include [published TeX](../docs/Publisher.md),
[author and research group copies](../docs/Labs.md), [reading lists](../docs/Collections.md),
[Scientific Reports articles](../sources/journal.tsv), [archived texts](../docs/Archives.md),
[LaTeXML renderings](../sources/articles.tsv), [reformatted manuscripts](../sources/tex.jsonl),
[349 concatenated TeX editions](../docs/Proofs.md) with per-paper attribution,
[1,813 many-body papers](../docs/ManyBody.md),
[107 physics papers from research datasets](../docs/Research.md),
[1,284 archived preprints](../docs/Preprints.md) and
[199 July 2023 TeX manuscripts](../docs/July.md).
Published editions have their own pagination. Converted text is useful for
search and can introduce transcription errors. The [classic concordance](../docs/Classics.md)
records section structure separately from the text inventories.

### Metadata sources

The [manifest](metadata.tsv) lists 529 files totaling 4,405,126,924 bytes.
`mirror` downloads missing files from two GitHub repositories at the revisions
below. It checks each file's size and SHA-256 digest, stores a compressed
copy locally and writes a receipt to SQLite.

| Source | Included records | Provenance and limitations |
| --- | --- | --- |
| [R. Stuart Geiger, ArXiV Archive (2020)](https://doi.org/10.5281/zenodo.1463242) | Legacy identifiers and numeric months 0704 through 1012 | [176 category files](https://github.com/staeiou/arxiv_archive/tree/f043eb1d71da6ed2fb9eac63ab8707359ff606ea/processed_data/20200101/per_category) from the harvest completed 2020-01-02. Only the primary category file contributes each paper. Cross-listed categories remain searchable. |
| [Guanqun Yang, ArxivDB](https://github.com/guanqun-yang/ArxivDB/tree/8a6c32f9bbc74edbf770ac2bcbecd1c1239e5604/data) | Numeric months 1101 through 2612 | 353 JSONL files with titles, authors, abstracts and categories. The [upstream watermark](https://github.com/guanqun-yang/ArxivDB/blob/8a6c32f9bbc74edbf770ac2bcbecd1c1239e5604/data/state.json) is 2026-12-29. December is a partial month. |

The cutoff uses the identifier month because a submission date can straddle a
month boundary. The historical files sometimes encode identifiers as floating
point numbers. `geiger_id` restores the month and fixed-width suffix with
decimal arithmetic and rejects ambiguous rounding. The original category files
preserve early 1991 and 1992 identifiers.

The two sources cover different dates. Either may omit papers or list
outdated titles and revisions. Neither gives reliable licenses for
individual versions.

`inventory` counts identifiers by year, including local deletion markers.
It checks for missing months and gaps between 1 and the highest number in
each month. A gap may reflect a numbering decision or missing metadata.
The scan cannot detect missing numbers after the last observed identifier.
Legacy identifiers follow separate sequences for each archive.
The [reference inventory](inventory.json) records 414,113 legacy and
2,908,218 numeric identifiers, with all 237 months from April 2007 to
December 2026 represented. It lists 14 unused numerical slots. Compare
a fresh mirror-only identifier set with the reference using the command below.

```sh
python3 -m literature inventory | diff -u literature/inventory.json -
```

To audit the inventory itself, run `python3 -m literature.snapshot` and compare
`literature/.cache/metadata.tsv` with `literature/metadata.tsv`. This checks the
pinned Git trees and blob identifiers against the source bytes and recomputes
the manifest without overwriting the reviewed version.

## Selection and search

The reading queue includes every active `quant-ph` record, including
cross-posts. Other papers qualify through [terms in the title or abstract](catalog.py),
explicit arXiv citations or direct document links. Each paper counts once.
A search for "harmonic oscillator" also finds classical work. Alternate
spellings, TeX notation and translations may hide relevant papers.
Add `--selected` to restrict a search to the queue.

```sh
python3 -m literature show 1912.02324
python3 -m literature search 'spectral theorem' --selected
python3 -m literature search 'Lüders' --scope abstracts --limit 5
python3 -m literature search 'projective measurement' --scope passages --source russo
```

`search` matches literal substrings without regard to case. Searching
abstracts can be slow because the command decompresses them on demand.

`show` lists the source, local editions, incoming citations and known versions.
Even with a version suffix, you get one metadata record per article.
The latest observation takes precedence. Ties go to the last import.

For a legacy citation such as `math.AG/0206203`, the parser tries the exact
identifier first. It links to `math/0206203` only if that record is active
and lists the cited subject, ignoring case. The passage keeps its spelling.

If you imported texts before metadata, run `python3 -m literature normalize-citations`.
You can repeat this command. It changes only citation rows and reports each
mapping. It resolved 58 aliases in 70 mentions in the recorded import.
It leaves missing digits and other typos for review.

## Ranked offline search

If Python's SQLite includes [FTS5](https://www.sqlite.org/fts5.html),
build the optional search index after loading the desired sources.
The first command uses a single low-priority process on Linux.

```sh
nice -n 15 python3 -m literature index
python3 -m literature find 'spin precession' --limit 3
python3 -m literature find --expr '"Born rule" OR "projection postulate"' --scope abstracts
python3 -m literature find --expr '"positive operator" AND probability' --source reformatted/0809.1714
python3 -m literature find 'dephasing' --source rendered/2401.07302
```

`find` returns separate ranked lists for the selected papers and all parsed
passages. `--limit` defaults to five per list. Paper searches include titles
and abstracts, with a higher weight on titles. `--source` restricts passage
searches to a single edition. Ordinary queries require all terms, ignoring
case, punctuation and most Latin accents. `--expr` enables FTS5 syntax such
as quoted phrases, `AND`, `OR`, `NOT`, `NEAR` and prefix searches like
`entangl*`. Use `search` for literal substrings or if FTS5 is unavailable.

To include papers outside the reading queue, build the larger, independent
`--all` index. It covers every active title and abstract. It omits the
passage table, so either index works on its own. Allow several GiB for
this option and more during a rebuild.

```sh
nice -n 15 python3 -m literature index --all --progress
python3 -m literature find --all --expr 'title:"rotational inertia"' --limit 3
```

Each passage result gives a highlighted excerpt, source key, revision, path
and digest. The locator identifies the lines, PDF page or HTML fragment.
Where possible, the link opens the pinned file or versioned arXiv rendering.
`overlapping_claims` lists [claims](claims.json) that cite the same passage
in that edition. Check the passage against the formal hypotheses.

Keep the catalog and both indexes local. The default indexes,
`quantum.sqlite.fts.sqlite` and `quantum.sqlite.fts-all.sqlite`, store search
terms and article identifiers. The catalog supplies the text.

* The reading queue index checks the database and its write-ahead log for
  replacements and changes in size or timestamp.
* The full article index tracks commits to the papers table through SQLite
  triggers. Imports that add only passages can reuse it. Older catalogs use
  file checks until a writable import installs the triggers.

After an import, source change or checkpoint, run `index` if the cache is
stale. Use `index --force` to rebuild an unchanged cache. Each rebuild
checks the replacement before swapping files, so allow room for two copies.
Use the same `--db` path for `index` and `find`.

## Topic inventory

`topics` scans the queue once, read-only. It matches [phrases](topics.py)
against titles and abstracts, including papers found through citations.
Each paper counts once per matching area. Areas, subtopics and
`beyond_checklist` can overlap. See [Claims.md](Claims.md) for reviewed
theorem links.

```sh
python3 -m literature topics --month 2017-04 --area composite --query entanglement --limit 5
python3 -m literature topics --area waves --query 'uncertainty relation' --without-text --limit 3 --format markdown
python3 -m literature topics --area unmatched --month 2024-05 --limit 10
python3 -m literature search 'Larmor' --scope passages --source rendered/2406.17522
```

Use `--limit` to choose how many examples to show. The default is zero.
The counts include all matches. The command sorts examples by identifier
month, newest first, then by descending identifier. Area phrases tolerate differences in punctuation, case and
selected German diacritics. `--query` is a case-insensitive literal substring.
`--without-text` excludes IDs with a linked local edition. The optional
`--metadata-license` filter requires an exact catalog value. Both mirrors
lack reliable license metadata. The [access instructions](#authorized-bulk-tex)
explain how to check an edition before indexing it.

The final command finds Larmor precession on page 5 of a PDF. Neither the
title nor the abstract mentions it in terms the topic search recognizes.
Search the passages before you rule out a paper.

Reproduce the reference counts after the pinned metadata, books, manuscripts
and article renderings have been indexed. Local additions can change these
counts. In [topics.json](topics.json), `month_columns` names each position in
the monthly arrays. An absent month has no matches under the current filters.

```sh
python3 -m literature topics | cmp literature/topics.json -
python3 -m literature topics --format markdown | diff -u literature/Topics.md -
```

## Other metadata inputs

Import a locally acquired [arXiv JSONL snapshot](https://www.kaggle.com/datasets/Cornell-University/arxiv)
or another file with the same fields. Give the observation date and, where
available, a trusted digest of the file as stored. Gzip and XZ inputs are supported.
Large imports checkpoint every 10,000 lines by default. Adjust the interval
with `--chunk-rows N`. Resume with the same file, label and date. A digest change
starts a new batch. The report identifies unfinished imports and the number
of lines committed. A resumed compressed stream may need to decompress the
prefix to seek to the saved offset.

```sh
python3 -m literature import "$JSONL" --source local-archive \
  --as-of "$OBSERVATION_DATE" --sha256 "$FILE_SHA256"
```

For direct [OAI-PMH access](https://info.arxiv.org/help/oa/index.html), run one
harvester at a time. These commands use all categories and the `arXivRaw` format.

```sh
python3 -m literature harvest --name baseline --pages 1
python3 -m literature harvest --name baseline
python3 -m literature harvest --name later-update --from 2026-12-27
```

The optional start date is an inclusive metadata modification date. Use a
complete baseline before relying on incremental updates. Pages are stored by
SHA-256 under `oai/` beside the database. The continuation token and metadata
are committed together. An expired token triggers replay of the last committed
day. The client spaces requests by at least three seconds and honors
`Retry-After`. Reusing a completed harvest name leaves the database unchanged.
The tests use sample responses in the same format as the service. The pinned mirror replay uses no live
OAI connection. The reader follows arXiv's published
[record format](https://github.com/arXiv/oaipmh/blob/956e38f6928108c3a991d6ff442ba961c4f4776b/oaipmh/templates/record_formats.xml)
and [modification order](https://github.com/arXiv/oaipmh/blob/956e38f6928108c3a991d6ff442ba961c4f4776b/oaipmh/processors/db.py).
Per-version source flags and sizes are preserved when present.

## Local full texts and books

The [reading list](../sources/reading.json) identifies public author
manuscripts, books and lecture notes by commit, content digest and rights
label. A repository manuscript can differ from its corresponding arXiv
revision. The [book registry](books.json) separately tracks Dirac, von Neumann,
Sakurai and Napolitano, Hall and Teschl. The catalog marks an edition as `missing` until you import a local copy
under its key. Check the edition against the book before you index it.

```sh
python3 -m literature parse "$BOOK_PDF" --source hall --kind book \
  --title 'Quantum Theory for Mathematicians' \
  --revision 'Graduate Texts in Mathematics 267, Springer, 2013' \
  --url https://doi.org/10.1007/978-1-4614-7116-5 --license "$ACCESS_BASIS"
```

For an article use `--kind paper --paper ID`. Input can be a file or directory
containing UTF-8 TeX, BibTeX, Markdown, plain text, text-bearing PDFs or
complete LaTeXML article HTML. The offline `--format html` reader uses
article fragments as locators when available and preserves TeX from MathML
without fetching links or executing scripts.
Legacy TeX can also use explicit `inputenc` declarations for Latin-1, Latin-9
or Windows-1252. A JabRef Windows-1252 header is recognized in bibliographies.
`--format tex` includes bibliographies. Poppler yields physical page numbers.
Scans need separate OCR. Source ranges are one-based lines. The parser strips
simple TeX comments without evaluating macros, following inputs or compiling
documents. It recognizes explicit arXiv markers, URLs and common bibliography
fields. Classification and citation extraction are heuristic.

Every file has a SHA-256 of the original bytes. The document hash is SHA-256
over a sequence in file order, one UTF-8 `json.dumps([path, digest],
ensure_ascii=False)` plus LF per file. `parse --sha256` checks this aggregate
inside the transaction. A failed replacement leaves the previous text and
citation rows intact.

## Authorized bulk TeX

The [bulk archive guide](../docs/Bulk.md) covers the parallel PDF path,
including the `--pdf` mode, printed revision checks and resuming an import.

Use a local uncompressed `arXiv_src_yymm_NNN.tar` and an independently trusted
outer SHA-256 or a trusted local copy of the publisher's `arXiv_src_manifest.xml`.
The [bulk data documentation](https://info.arxiv.org/help/bulk_data.html)
describes acquisition. The [S3 distribution](https://info.arxiv.org/help/bulk_data_s3.html)
can incur requester charges. This command only reads an existing local archive.

To identify a candidate tar, start with an article ID from a topic search.
`locate` reports the public record, available rights metadata, local source
editions and the expected archive filename pattern. If given a local publisher
manifest, it narrows the list by numeric identifier ranges where available.
For legacy IDs or missing bounds it conservatively returns the whole month.
A listed tar may lack usable TeX for the paper.

```sh
python3 -m literature locate 1704.03714
python3 -m literature locate 1704.03714 --manifest "$MANIFEST"
python3 -m literature bulk "$ARCHIVE" --manifest "$MANIFEST" --paper 1704.03714
```

Repeat `--paper ID` to restrict parsing to specific indexed articles, including
those outside the queue. A version suffix requires that exact suffix in the
member name. On a full pass, an absent requested member results in a nonzero
exit status. `--metadata-license VALUE` restricts new parses to exact catalog
matches. Missing values fail this filter. A metadata label can refer to a
different version. Confirm authorization for the actual copy independently.
For the whole reading queue, omit `--paper`.

```sh
python3 -m literature bulk "$ARCHIVE" --sha256 "$ARCHIVE_SHA256" --limit 10
python3 -m literature bulk "$ARCHIVE" --sha256 "$ARCHIVE_SHA256"
```

The alternative `--manifest PATH` verifies the file name, size and published
tar `md5sum` to detect transfer errors. MD5 cannot authenticate a source.
Both modes record a SHA-256 for resuming the same archive.

Each `.gz` member can hold a TeX file or a tar of TeX and BibTeX files.
The default reads the selection queue. `--all-indexed` admits every active
article in the local index. The importer records `metadata_missing`, `deleted`,
`not_selected`, `license_unmatched`, `failed` or `indexed` per examined member
in `bulk_members`. Members outside an explicit request are counted separately.
Rerunning reconsiders selection and metadata misses, skips verified successes and
reports existing failures. Use `--retry-failed` to reattempt them. Exit status
is nonzero on parsing failures. Detailed issues remain in SQLite alongside the
archive hash and member path. A member digest identifies the edition where no
version suffix was provided.

No member is extracted to disk. The reader rejects traversal, absolute paths,
links, special files and duplicate normalized paths inside a source bundle.
The limits are 100,000 outer members, 32 MiB per compressed source, 64 MiB
expanded and 4,096 inner members. TeX is never executed. Tests use synthetic
archives. A separate temporary fixture made from three pinned author
manuscripts reproduced their direct document hashes after stop and resume.
No official bulk full texts are included.

## Checking the claims

The [claim index](Claims.md) links each passage to Lean definitions and
theorems. For hydrogen, [one proof](../QM/Coulomb/Hydrogen.lean) constructs
an N²-dimensional subspace at each principal quantum number N.
[A second proof](../QM/Coulomb/Multiplicity.lean) shows that this subspace
is the entire eigenspace.

```sh
python3 -m literature check --require-mirror --require-links
python3 -m literature links > literature/Claims.md
python3 -m literature lean-checks | lake env lean --stdin
```

`check` validates SQLite integrity, foreign keys, inventory receipts and the
[claim ledger](claims.json). A located claim requires the recorded revision,
file hash and both endpoint lines, or every specified HTML fragment or physical
PDF page. Rendered article claims also check the linked arXiv ID, version
and file digest against the [article inventory](../sources/articles.tsv).
Reformatted manuscripts carry a separate edition digest and an article ID.
Their wording and pagination may differ from versions on arXiv. Run the last
command after building the Lean modules. It imports every module under `QM/`
and emits `#check` and `#print axioms` for each distinct declaration.
Read the cited passage and compare its assumptions and conclusion with the
Lean statement. The compiler checks the proof only.

The [arXiv terms](https://info.arxiv.org/help/api/tou.html) cover descriptive
metadata. Full texts have separate, version-specific rights. Only index
material you are authorized to use. Keep the database, original texts and
downloads out of version control. All default cached files are ignored.
