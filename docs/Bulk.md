# Reading local arXiv bulk archives

Use this importer with a local, authorized, uncompressed arXiv tar. The
[arXiv bulk data guide](https://info.arxiv.org/help/bulk_data.html) describes
the available copies and [S3 access](https://info.arxiv.org/help/bulk_data_s3.html).
Retrieval from S3 can incur charges. These commands work offline.

Use `bulk` for one tar with a manifest or SHA-256. Use [`shards`](#plan-and-resume-a-directory)
for a local directory with a manifest. Both write new editions to the
catalog selected by `--db`. To keep a reference snapshot unchanged, import
the metadata into a separate writable catalog first. FTS sidecars are
specific to one catalog state. Rebuild them after importing new text.

## Find an archive

After loading the [metadata](../literature/README.md#reproduce-the-indexed-collection),
run from the repository root. Supply the path to an independently trusted
`arXiv_pdf_manifest.xml` in `PDF_MANIFEST`, or omit the manifest to see the
expected filename pattern.

```sh
python3 -m literature locate 2407.17325 --pdf
python3 -m literature locate 2407.17325v2 --pdf --manifest "$PDF_MANIFEST"
```

PDF archives have names like `arXiv_pdf_2407_001.tar`. The locator narrows
the month by the inventory’s numeric bounds where both endpoints are usable.
For older subject identifiers, absent bounds or incompatible number widths,
it lists the whole month. A candidate tar can lack the requested version.

## Import and read a PDF

Set `PDF_TAR` to a local archive and install Poppler’s `pdftotext`.
The two integrity options are alternatives. Choose either a trusted manifest
or an independently obtained SHA-256 of the complete tar.

```sh
python3 -m literature bulk "$PDF_TAR" --pdf --manifest "$PDF_MANIFEST" --paper 2407.17325v2
python3 -m literature bulk "$PDF_TAR" --pdf --sha256 "$PDF_TAR_SHA256" --paper 2407.17325v2
python3 -m literature read 2407.17325v2 --format pdf --locator p1
```

The `arXivPDF` manifest must have exactly one matching entry, with either the
bare filename or its `pdf/` prefix, a byte count and a matching `md5sum`.
MD5 checks transfer integrity only. Authenticate the manifest independently.
Both modes compute the outer SHA-256 before parsing any member. Manifest
mode computes MD5 and SHA-256 in one sequential pass.

The importer accepts paths like `2407/2407.17325.pdf`,
`2407/2407.17325v2.pdf` and `0101/quant-ph0101001.pdf`. It checks for
a unique dated arXiv ID and version on page one with the
[shared PDF verifier](../literature/arxiv_pdf.py). The stamp must agree with
the filename ID and any filename version. A filename without a suffix
acquires its version from this stamp. That version can differ from the
latest metadata revision.

A request for `v2` skips a valid `v1` copy. An unversioned request accepts
any verified version. Missing, ambiguous and contradictory stamps fail.
An unversioned PDF with no verifiable stamp cannot establish a versioned
match. Some historical PDFs therefore remain unindexed.

## Plan and resume a directory

Set `DB` to a writable metadata catalog and `PDF_DIR` to the directory
containing the `arXiv_pdf_YYMM_NNN.tar` files. A partial collection works.
For TeX, omit `--pdf`, point at the directory of `arXiv_src_YYMM_NNN.tar`
files and supply the `arXivSRC` inventory.

```sh
python3 -m literature --db "$DB" shards "$PDF_DIR" --pdf --manifest "$PDF_MANIFEST" --plan
python3 -m literature --db "$DB" shards "$PDF_DIR" --pdf --manifest "$PDF_MANIFEST" --month 2407 --limit 10 --progress
python3 -m literature --db "$DB" shards "$PDF_DIR" --pdf --manifest "$PDF_MANIFEST" --progress
python3 -m literature --db "$DB" read 2407.17325v2 --format pdf --locator p1
```

The [planner](../literature/bulk_shards.py) opens the catalog read-only
with `--plan`. It checks manifest names and local file sizes without
opening a tar or verifying its contents. It takes the intersection of the
manifest and the named directory, with no recursion. Unlisted local tars
are counted and ignored. Listed archive symlinks, ambiguous names and
duplicate inventory entries are rejected.

The plan ranks archives first by the number of matching IDs without any
local text, then by total candidate IDs and filename. Articles in the
reading queue take priority by default. `--all-indexed` widens the pool.
`--metadata-license` filters the estimate and new imports. Repeating
`--paper` instead ranks by the requested IDs and narrows the possible
shards. A versioned request still requires revision evidence at import.
The `without_text` estimate concerns any local edition of an ID. Overlapping
ranges and whole-month estimates for historical archives can count one ID
in several rows. The estimate controls order only. Each tar is processed
in member order, and a newly discovered citation can expand the queue for
a later run.

`--limit` applies across the entire run and counts only newly parsed
editions. Progress goes to stderr. The JSON result records each visited
tar's SHA-256 and outcome. `scanned_to_end` refers to this run's local
candidates, with no implication about absent archives. A malformed tar or
integrity error stops the run. Valid documents committed before the error
survive. Fix the offending archive and rerun the same command.

For full scans without `--paper`, the importer records a completion hint
in `bulk_shards`. A subsequent run can skip opening a tar when the trusted
inventory checksum, byte count and local file attributes match, the
per-member receipts and their documents are present, and earlier selection
misses remain ineligible. An interrupted shard is reverified before more
members are imported. Failed members stay visible until a successful retry
with `--retry-failed`. A `reused_receipt` result describes the earlier
verified import. Use `--rehash` to check the bytes again, particularly if
file identity or timestamps are unreliable. Explicit `--paper` requests
always recheck the candidate archives.

## Selection and resume

By default the importer checks the reading queue. Repeat `--paper ID`
for specific indexed papers or use `--all-indexed` for every active indexed
record in this tar. Use `--metadata-license VALUE` for an additional exact
match on new imports. Missing license values fail that filter. Check rights
for the particular edition independently, even when the metadata matches.

```sh
python3 -m literature bulk "$PDF_TAR" --pdf --manifest "$PDF_MANIFEST" --limit 10
python3 -m literature bulk "$PDF_TAR" --pdf --manifest "$PDF_MANIFEST"
python3 -m literature bulk "$PDF_TAR" --pdf --manifest "$PDF_MANIFEST" --retry-failed
```

Each successful database transaction records the text, page locators,
citations and a receipt in `bulk_members`. Receipts use the archive SHA-256
and member ordinal. PDF source keys take the form
`bulk-pdf:2407.17325v2:<member SHA-256>`. On resume, a matching receipt
recovers the stamped version without running Poppler again. Missing or stale
documents are parsed again. Metadata and selection misses are reconsidered.
Parsing failures are reported again unless `--retry-failed` requests a retry.
Receipts for inexpensive metadata or selection misses are batched in
groups of up to 512. An interruption can leave a few of those decisions
to repeat. Successful parses and parsing failures commit individually.

Identical bytes under another ordinal or in another tar can reuse a
previously verified document for the same ID and revision. These count
as `duplicate`, and each member still gets its own receipt. Distinct
versions or incompatible stamps cannot borrow evidence from a duplicate.

The command reports counts, a sample of issues and `requested_not_seen`.
With `--limit`, check `scanned_to_end` before treating an absent ID as
missing from the archive. Failures and unavailable explicit requests give
a nonzero exit status after a full scan. Valid papers stay committed.

## TeX and safety limits

For [TeX archives](../literature/README.md#authorized-bulk-tex), omit `--pdf`
from both commands and use `arXiv_src_manifest.xml` with its `arXivSRC` root.
A versioned TeX request requires that suffix in the gzip member name.

```sh
python3 -m literature locate 2407.17325 --manifest "$SRC_MANIFEST"
python3 -m literature bulk "$SRC_TAR" --manifest "$SRC_MANIFEST" --paper 2407.17325
```

The [reader](../literature/bulk.py) hashes the tar incrementally, discards
processed headers and skips out-of-scope payloads. No member is unpacked
to disk. Links, special files, unsafe paths and oversized inputs are rejected.
Each header chain, including PAX or GNU extensions, is capped at 64 KiB.
The importer checks member extents and requires the two zero blocks ending
a complete tar, with only zero padding afterwards. Keep files unchanged
during import. Limits are 100,000 outer members and 100 MiB per PDF. TeX uses a 32 MiB gzip
limit, a 64 MiB expansion limit and at most 4,096 nested members. No TeX is
executed.

## Validation

Run the synthetic archive tests from the repository root.

```sh
python3 -m unittest literature.tests.test_bulk literature.tests.test_shards
```

An additional local replay packaged two [pinned PDFs](Archives.md)
in a temporary test tar with unversioned filenames. A manifest import
stopped after one document. A SHA-256 resume imported the other. A second
manifest replay skipped both and the reader reproduced the original text
and locators for all 16 pages of `2407.08828v1` and all six pages of
`2407.17325v2`. A request for `2407.17325v3` correctly reported a miss.
The standalone reader replayed those two papers plus one byte-identical
copy in three temporary shards. It indexed one paper before a global
limit, added the other on resume, linked the duplicate and reused all
three receipts on the next run. A forced rehash and a comparison of all
22 page texts and locators passed. These tests used previously verified
files and synthetic inventories. No official bulk archive was downloaded.
