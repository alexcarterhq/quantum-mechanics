# Look up a paper without building the archive

Run these commands in the folder containing `literature/` and `sources/`.
The reader needs Python 3.11 or newer. PDF text extraction uses Poppler’s
`pdftotext`. No Python packages or API keys are required.

## Find a particular passage

```sh
python3 -m literature lookup 'https://arxiv.org/pdf/1607.03236v3#page=16' --text
python3 -m literature lookup 'https://arxiv.org/html/2404.11272#S5.E34' --text
python3 -m literature lookup 'quant-ph/0603175v3' --text --locator p4
python3 -m literature lookup 1902.02110v6 --text --contains Mandelstam
python3 -m literature lookup 2512.04066v2 --text --locator L180-L182
```

The first example locates Lemma 15 and reports the reviewed claim
`measurement.union_bound`. The second resolves a formula about coherent
states. The third uses a legacy arXiv identifier. The fourth opens a
publisher-hosted TeX source. The fifth reads a passage about bosonic
operators from a concatenated TeX edition. Returned excerpts belong to the indicated file
and license. Consult the typeset source for the layout of equations.

## Choose the amount to download

```sh
python3 -m literature lookup 2612.29586 --plan
python3 -m literature lookup 2612.29586
python3 -m literature lookup 2612.29586 --text --format tex
python3 -m literature lookup 2612.29586 --text --format tex --offline
```

- `--plan` lists the pinned metadata file and known editions without downloading anything.
- A plain lookup verifies one metadata file and returns the article’s title, authors,
  abstract, categories, observation date and provenance when available.
- `--text` also reads **one eligible edition**. Choose a specific edition with
  `--source` and the key from `--plan`. Use `--locator`, `--contains`, `--limit`
  and `--offset` to select passages. The default limit is one.
- `--offline` forbids downloads. Verified files remain under `literature/.cache/`.
  The command parses into an in-memory SQLite database and leaves any full index alone.

The lookup treats the input URL as an identifier. By default it only accesses
pinned public repositories over HTTPS. A local copy with a mismatched digest stops
the lookup. Repository content is read as data. TeX is never executed.
The single-file metadata selection uses numeric prefixes from 2011 onward
and a compact table of historical primary categories before 2011. The
table stores one category code per identifier slot, with zero for an unused slot.

## Check a PDF outside the text inventory

When direct access to arxiv.org is available, the following option makes a
single HTTPS request to the official PDF endpoint for the normalized identifier.
This path still uses the indexed metadata file. For large jobs, use an
authorized bulk archive.

```sh
python3 -m literature lookup 1607.03236v3 --arxiv-pdf --locator p16
python3 -m literature lookup 1607.03236v3 --local-pdf /path/to/paper.pdf --locator p16
```

The local option also works with `--offline` once the metadata file is cached.
Both modes verify the dated stamp on the first page. A conflicting, missing
or ambiguous stamp stops the lookup. The stamp identifies a revision but anyone
can edit a local PDF. Use `--sha256` with an independently trusted digest to
check the exact file bytes. These one-off PDFs stay in memory and do not get
added to the pinned inventory. They receive no reviewed claim links.

## Identify derived text

```sh
python3 -m literature lookup 1303.0733 --text --format tex
python3 -m literature lookup 2104.10866v2 --text --locator p2
python3 -m literature lookup 2001.01722 --text --format txt
```

These examples respectively use archived TeX, a PDF with an arXiv stamp,
and a derived Typst transcription indexed as text. A passage marked
`derived_typst` can help locate a paper. Check mathematical expressions in
the original edition before using them.

The [many-body archive](../docs/ManyBody.md) provides two additional formats.

```sh
python3 -m literature lookup 'https://arxiv.org/html/2402.11014v2#S3.E44' --text
python3 -m literature lookup 0807.4878 --text --format txt --locator L1-L1
```

The first reads the fermionic anticommutation relations from an `archived_html`
edition. The second opens the title of Jafari’s lecture on the Hubbard model.
Its `extracted_pdf_text` edition uses lines of a text file. Page boundaries in
the original PDF are unavailable. An `extracted_stamp` identifies a version
only when the dump retains a dated arXiv mark. An unversioned dump is
excluded from requests for a specific version.

The [research datasets](../docs/Research.md) retain dated marginal stamps in
some extracted texts. Their LaTeXML source files have no verified revision.
For these HTML copies use an unversioned ID, even when the archived filename
contains a version suffix.

```sh
python3 -m literature lookup 1912.00206v2 --text --format txt --locator L91-L94
python3 -m literature lookup 2406.07305 --text --source research/2406.07305 --locator '#S4.p5.16'
```

The [archived preprints](../docs/Preprints.md) include PDFs with individual
license records and text extractions from older physics collections. The PDF
reader also checks a shared 657,857-byte rights file. Text extractions use
the original GitHub lines, including for historical `physics/` identifiers.

```sh
python3 -m literature lookup 2111.04109v2 --text --format pdf --locator p6
python3 -m literature lookup physics/0509155v1 --text --format txt --locator L64-L68
```

The [July 2023 TeX manuscripts](../docs/July.md) use the unversioned
article ID and GitHub source lines. Directory suffixes such as `v1` describe
the archived folder. The reader does not treat them as independently
verified arXiv versions. Bibliography files use `--format bib`.

```sh
python3 -m literature lookup 2307.16327 --text --format tex --locator L216-L219
```

## Read a book or lecture

The [book and lecture reader](../docs/Notes.md) finds sections in the
registered teaching editions. Index only the course you want, then use a
heading or source line to find the passage. The [textbook guide](../docs/Books.md)
shows how to look up an OpenStax equation by its CNXML ID or read a
displayed derivation in Čertík’s reStructuredText.

```sh
python3 -m sources --fetch --only osborne
python3 -m sources.notes osborne --headings --contains Coulomb
python3 -m sources.notes osborne --path lec16.tex --lines L40
```

## Interpret the result

The `metadata` object describes the indexed record, which may be newer or
older than a requested manuscript revision. Check the requested version
against the version in each passage. Version labels can come from a
dated stamp, an HTML header or a pinned publisher filename. A journal
edition linked by bibliographic evidence has its own page numbering and
is excluded from explicit arXiv PDF, HTML and version requests.

| Text status | Meaning |
| --- | --- |
| `available` | At least one passage matched the request. |
| `metadata_only` | The catalog has a record and no reviewed text edition. |
| `version_unavailable` | No reviewed file supports the requested revision. |
| `no_matching_file` | The source, edition or format filter ruled out all files. |
| `no_matching_passage` | The chosen file contains no matching passage at that offset. |

Article identity and file integrity do not guarantee that a transcription is
complete or every equation was extracted correctly. A citation match identifies
a location to inspect. The corresponding proofs are checked separately by Lean.

## Textbook connections

Use `python3 -m literature.concordance --edition dirac4 --section 39` for
the hydrogen chapter, or `python3 -m literature.concordance --theorem QM.Coulomb.bound_subspace --types`
for the reverse lookup. These reviewed matches include assumptions and
limits, and run offline with no article database.
