# From a reading passage to a Lean declaration

Start with [the annotated claims](Claims.md) to see how assumptions such as a
positive branch probability, an operator domain or a field sign affect a
prediction. [Archive coverage](../docs/Arxiv.md) records a separate comparison
against selected live arXiv records. The [topic inventory](Topics.md) shows
how many candidate papers have local text for each physics area.
For a single paper use the [standalone reader](Lookup.md).
Use [ranked offline search](#ranked-offline-search) to jump to a paper or
a passage and see any overlapping reviewed claims.

The pipeline keeps four things separate. A metadata row means a title and
bibliographic information were indexed. The reading queue is a broad topical
filter. A parsed source has actual text, locations and hashes. A claim has a
reviewed connection to named Lean declarations, whose proofs must be checked by
the compiler.

## Try the offline sample

Run from the repository root with Python 3.11 or newer and SQLite. Python uses
only the standard library. Local PDF extraction additionally needs Poppler’s
`pdftotext`. The source checkout and inventory maintenance commands use Git.

```sh
python3 -m unittest discover -s literature/tests -v
python3 -m literature --db literature/.cache/sample.sqlite import literature/sample.jsonl \
  --source sample --as-of 2026-12-27
python3 -m literature --db literature/.cache/sample.sqlite search metrology --selected
python3 -m literature --db literature/.cache/sample.sqlite report
```

The [sample](sample.jsonl) combines five ArxivDB bibliographic records with
short synthetic search fixtures in the `abstract` fields. The fixtures are
for testing only. Three records carry `quant-ph`, one matches a topic in
a different category and one is outside the queue. The tests use temporary
databases, mocked OAI pages and synthetic PDF and bulk archive fixtures.

## Reproduce the indexed collection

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

The pinned replay indexed **3,322,331 distinct article identifiers**,
including 194,871 with a `quant-ph` category. It matched 150 selected
[arXiv records](../sources/arxiv.json) retrieved directly from the API via
Sider Scholar. See the [identifier audit](../docs/Arxiv.md) for limits of
coverage and the results for the 14 gaps in numerical identifier ranges.

Two independent parses produced identical [row digests](../sources/digests.json)
across **6,978 editions, 8,741 files, 1,940,470 passages and 41,313 citation rows**.
These include 35 book or lecture sources and multiple versions of some papers. Of 291,147 reading candidates, 6,229 distinct articles had local text
and 284,918 lacked a local edition. The texts contained 21,542 distinct arXiv
references, of which 40 remained unresolved as printed. See the
[citation review](../docs/Citations.md) for separate proposed corrections.

The [historical editions](../docs/Historical.md), [lecture guide](../docs/Notes.md)
and [book guide](../docs/Books.md)
give chapter keys, line references and Lean comparisons. The book parser
preserves MathML and source IDs in OpenStax CNXML. The reStructuredText
reader retains displayed mathematics from Čertík’s reference. For local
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

Allow at least 6 GiB of free disk space for the metadata cache and working
database. Budget about 14 GiB for the literature replay including working
space and more for the optional search indexes. The [manifest](metadata.tsv)
lists 529 files totaling 4,405,126,924 source bytes. `mirror` downloads missing files from
two pinned public GitHub repositories. It verifies size and SHA-256, caches JSONL
locally as gzip and commits a SQLite receipt with each processed file. Run the same
command after interruption. `mirror --offline` uses the existing cache for any
outstanding files. Completed receipts are skipped. The default database is
`literature/.cache/quantum.sqlite`. Place `--db PATH` before a literature command
to select another database.

| Source | Included records | Provenance and limitations |
| --- | --- | --- |
| [R. Stuart Geiger, ArXiV Archive (2020)](https://doi.org/10.5281/zenodo.1463242) | Legacy identifiers and numeric months 0704 through 1012 | [176 category files](https://github.com/staeiou/arxiv_archive/tree/f043eb1d71da6ed2fb9eac63ab8707359ff606ea/processed_data/20200101/per_category) from the harvest completed 2020-01-02. Only the primary category file contributes each paper. Cross-listed categories remain searchable. |
| [Guanqun Yang, ArxivDB](https://github.com/guanqun-yang/ArxivDB/tree/8a6c32f9bbc74edbf770ac2bcbecd1c1239e5604/data) | Numeric months 1101 through 2612 | 353 JSONL files with titles, authors, abstracts and categories. The [upstream watermark](https://github.com/guanqun-yang/ArxivDB/blob/8a6c32f9bbc74edbf770ac2bcbecd1c1239e5604/data/state.json) is 2026-12-29. December is a partial month. |

The cutoff uses the identifier month because a submission date can straddle a
month boundary. The historical files sometimes encode identifiers as floating
point numbers. `geiger_id` restores the month and fixed-width suffix with
decimal arithmetic and rejects ambiguous rounding. The original category files
preserve early 1991 and 1992 identifiers.

The combined index has two observation dates. Either upstream can omit records
or retain stale titles and revisions. These mirrors do not supply reliable
per-version licenses. `inventory` counts identifier years, including any local
deletion markers. It checks whole missing numeric months and slots from one
through each observed monthly maximum. Gaps can reflect administrative choices
or absent metadata. The check cannot detect an omitted tail or certify
completeness. Legacy identifiers use separate numbering by archive.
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

The queue includes every active `quant-ph` record, including cross-posts,
and papers whose title or abstract matches a [listed term](catalog.py).
Explicit arXiv citations and directly linked documents add records from other
categories. Each article counts once. Broad terms such as “harmonic oscillator”
also admit classical work. Missing terminology, TeX variants and translations
can cause false negatives. `--selected` is optional.

```sh
python3 -m literature show 1912.02324
python3 -m literature search 'spectral theorem' --selected
python3 -m literature search 'Lüders' --scope abstracts --limit 5
python3 -m literature search 'projective measurement' --scope passages --source russo
```

Search uses case-insensitive literal substrings. Abstract searches decompress
fields as needed and can be slow. `show` returns article provenance, local source
editions, incoming citation locations and available version information.
A supplied version suffix resolves to the article’s
indexed record. The database keeps one current metadata record per unversioned
identifier. A newer observation takes priority, with the last imported record
winning ties.

For a legacy citation such as `math.AG/0206203`, the parser checks whether
the exact ID exists first. It links to `math/0206203` only if that record is
active and its category list includes the cited subject, ignoring case.
The passage retains the original spelling. If texts preceded the metadata,
run `python3 -m literature normalize-citations` to apply this check to
existing links. It modifies only citation rows, reports each mapping and can
be repeated. This resolved 58 aliases in 70 mentions in the pinned replay.
The pipeline does not guess corrections for missing digits or other typos.

## Ranked offline search

If Python’s SQLite includes [FTS5](https://www.sqlite.org/fts5.html),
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

Each passage result carries the source key, revision, file path and digest,
line range, PDF page or HTML fragment, and a short highlighted excerpt.
The link goes to the pinned source file or a versioned arXiv rendering
when possible. The exact local locator remains available for sources without
direct page or fragment links. `overlapping_claims` lists matching
[ledger IDs](claims.json) from that same edition and passage. Inspect the
full passage and the formal hypotheses before drawing conclusions.

These optional indexes sit beside the database. Their default filenames
are `quantum.sqlite.fts.sqlite` and `quantum.sqlite.fts-all.sqlite`.
They store token postings and article IDs. Text for the top results comes
from the read-only catalog. Keep all three files local. A replacement is
built separately, checked and
published atomically. Rebuilding can briefly require space for two indexes.
The focused index checks the database and its write-ahead log for changes,
including replacement, timestamps and size. The all-article index tracks
committed edits of the papers table via SQLite triggers. An import that
only adds source passages can therefore reuse the existing abstract index.
Read-only access to an older catalog uses the file checks until the next
writable import installs the triggers. After an import, source change or
checkpoint, rerun `index` if the cache is stale. `index --force` rebuilds
an unchanged cache. Use the same `--db` path before both subcommands.

## Topic inventory

`topics` opens the existing database read-only. It streams the current queue
once and checks the title and abstract of each candidate against the
[published phrase lists](topics.py). It counts each paper once per matching
area, including articles found only through citations. The subtopics and
areas overlap. A paper can also match a phrase in `beyond_checklist`.
These counts provide search leads. They do not represent reviewed claims.

```sh
python3 -m literature topics --month 2017-04 --area composite --query entanglement --limit 5
python3 -m literature topics --area waves --query 'uncertainty relation' --without-text --limit 3 --format markdown
python3 -m literature topics --area unmatched --month 2024-05 --limit 10
python3 -m literature search 'Larmor' --scope passages --source rendered/2406.17522
```

`--limit` bounds the example list, leaving the counts over all filtered results.
It defaults to zero. Examples are ordered by newest identifier month, then
descending ID. Area phrases tolerate differences in punctuation, case and
selected German diacritics. `--query` is a case-insensitive literal substring.
`--without-text` excludes IDs with a linked local edition. The optional
`--metadata-license` filter requires an exact catalog value. Both mirrors
lack reliable license metadata. The [access instructions](#authorized-bulk-tex)
explain how to check an edition before indexing it.

The final example searches the **body** of an article. Its PDF mentions
Larmor precession on page 5 even though the catalog title and abstract
lack a matching precession phrase. A topic gap in metadata alone cannot
establish a gap in the text or in Lean.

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
`Retry-After`. A finished name is idempotent. The committed test exercises this
protocol with recorded-format fixtures. The pinned mirror replay uses no live
OAI connection. The reader follows arXiv’s published
[record format](https://github.com/arXiv/oaipmh/blob/956e38f6928108c3a991d6ff442ba961c4f4776b/oaipmh/templates/record_formats.xml)
and [modification order](https://github.com/arXiv/oaipmh/blob/956e38f6928108c3a991d6ff442ba961c4f4776b/oaipmh/processors/db.py).
Per-version source flags and sizes are preserved when present.

## Local full texts and books

The [reading list](../sources/reading.json) identifies public author
manuscripts, books and lecture notes by commit, content digest and rights
label. A repository manuscript can differ from its corresponding arXiv
revision. The [book registry](books.json) separately tracks Dirac, von Neumann,
Sakurai and Napolitano, Hall and Teschl. A canonical edition remains `missing`
until a local source with its key is processed. An edition label is a catalog
assertion. Verify the edition of any supplied copy before indexing.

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
outer SHA-256 or a trusted local copy of the publisher’s `arXiv_src_manifest.xml`.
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

The [reference ledger](Claims.md) connects source passages to named Lean
definitions and theorems. For example, the hydrogen entries distinguish the existence
of an N²-dimensional subspace from proving that it exhausts the level.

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
Reviewing the meaning of a formal statement against its cited passage remains
a scientific task.

The [arXiv terms](https://info.arxiv.org/help/api/tou.html) cover descriptive
metadata. Full texts have separate, version-specific rights. Only index
material you are authorized to use. Keep the database, original texts and
downloads out of version control. All default cached files are ignored.
