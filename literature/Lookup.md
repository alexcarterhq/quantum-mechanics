# Look up a paper without building the archive

Run the commands in the directory that contains `literature/` and `sources/`.
Use Python 3.11 or later. You need Poppler's `pdftotext` for PDFs.
The reader uses the Python standard library and needs no API key.

## Find a passage

```sh
python3 -m literature lookup 'https://arxiv.org/pdf/1607.03236v3#page=16' --text
python3 -m literature lookup 'https://arxiv.org/html/2404.11272#S5.E34' --text
python3 -m literature lookup 'quant-ph/0603175v3' --text --locator p4
python3 -m literature lookup 1902.02110v6 --text --contains Mandelstam
python3 -m literature lookup 2512.04066v2 --text --locator L180-L182
```

| Paper | What to look for |
| --- | --- |
| `1607.03236v3` | The reader links Lemma 15 on page 16 to `measurement.union_bound`. |
| `2404.11272` | The HTML fragment identifies equation 34 on coherent states. |
| `quant-ph/0603175v3` | The reader accepts a legacy identifier and opens page 4. |
| `1902.02110v6` | The search finds "Mandelstam" in the publisher's TeX file. |
| `2512.04066v2` | Lines 180 to 182 discuss bosonic operators in a combined TeX file. |

Check the license for the file you read. Use the typeset edition to check
equation layout.

## Choose the amount to download

```sh
python3 -m literature lookup 2612.29586 --plan
python3 -m literature lookup 2612.29586
python3 -m literature lookup 2612.29586 --text --format tex
python3 -m literature lookup 2612.29586 --text --format tex --offline
```

- `--plan` lists the pinned metadata file and known editions without downloading anything.
- A plain lookup verifies one metadata file and returns the article's title, authors,
  abstract, categories, observation date and provenance when available.
- `--text` also reads one eligible edition. Choose a specific edition with
  `--source` and the key from `--plan`. Use `--locator`, `--contains`, `--limit`
  and `--offset` to select passages. The default limit is one.
- `--offline` forbids downloads. Verified files remain under `literature/.cache/`.
  The command parses into an in-memory SQLite database and leaves any full index alone.

The reader takes the article identifier from the URL. By default, it fetches
files over HTTPS only from the repositories in the manifests. It stops if a
local file has the wrong digest. It reads TeX as text without running it.

For papers since 2011, the numeric prefix selects the metadata file. For
older papers, a lookup table stores the primary category for each identifier
and reserves zero for unused numbers.

## Check a PDF outside the text inventory

Use `--arxiv-pdf` for one HTTPS request to the official arXiv PDF endpoint
or `--local-pdf` for a file on disk. Both options use the indexed metadata.
Use an authorized bulk archive for large jobs.

```sh
python3 -m literature lookup 1607.03236v3 --arxiv-pdf --locator p16
python3 -m literature lookup 1607.03236v3 --local-pdf /path/to/paper.pdf --locator p16
```

Once you cache the metadata, `--local-pdf` also works with `--offline`.
Both options check the date and revision stamp on the first page. The reader
stops if the stamp is missing, ambiguous or inconsistent with the request.
Someone can edit a PDF without changing its stamp. To check the file bytes,
pass an independently trusted digest to `--sha256`.

The reader keeps these PDFs in memory. It leaves them out of the inventory
and returns no reviewed claims for them.

## Identify derived text

```sh
python3 -m literature lookup 1303.0733 --text --format tex
python3 -m literature lookup 2104.10866v2 --text --locator p2
python3 -m literature lookup 2001.01722 --text --format txt
```

The examples use archived TeX, a stamped PDF and a Typst transcription.
Use `derived_typst` passages to locate the original. Check formulas there.

The [many-body archive](../docs/ManyBody.md) provides two additional formats.

```sh
python3 -m literature lookup 'https://arxiv.org/html/2402.11014v2#S3.E44' --text
python3 -m literature lookup 0807.4878 --text --format txt --locator L1-L1
```

The `archived_html` example gives the fermionic anticommutation relations.
The `extracted_pdf_text` example opens Jafari's lecture on the Hubbard model.
Use line numbers because the extraction loses PDF page boundaries. A dated
arXiv mark supplies the `extracted_stamp`. Version-specific requests exclude
files without a verified version.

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
displayed derivation in Čertík's reStructuredText.

```sh
python3 -m sources --fetch --only osborne
python3 -m sources.notes osborne --headings --contains Coulomb
python3 -m sources.notes osborne --path lec16.tex --lines L40
```

## Interpret the result

Compare the requested version with each passage. The `metadata` record may
describe a different revision. Version labels come from dated stamps, HTML
headers or publisher filenames. Journal editions have separate pagination.
The reader excludes them for explicit arXiv PDF, HTML and version requests.

| Text status | Meaning |
| --- | --- |
| `available` | At least one passage matched the request. |
| `metadata_only` | The catalog has a record and no reviewed text edition. |
| `version_unavailable` | No reviewed file supports the requested revision. |
| `no_matching_file` | The source, edition or format filter ruled out all files. |
| `no_matching_passage` | The chosen file contains no matching passage at that offset. |

Check equations against the original. Even when the file matches the
recorded digest, the transcription may omit text or misread a formula.
A citation points to a passage. Lean checks the corresponding proof.

## Textbook connections

Look up Dirac's section on hydrogen or find the textbook passages that
correspond to a theorem. Both commands work offline without the article
database. Each match lists its assumptions and limits.

```sh
python3 -m literature.concordance --edition dirac4 --section 39
python3 -m literature.concordance --theorem QM.Coulomb.bound_subspace --types
```
