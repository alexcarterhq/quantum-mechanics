# Archived preprints

The [manifest](../sources/preprints.tsv) adds **1,284 distinct papers** to the 5,477-edition catalog. It brings older atomic physics into the collection, including material outside the original keyword selection. Of these papers 198 carry quant-ph, 325 others match the keyword screen and 761 were identified by a broader review of physics categories, titles and abstracts.

| Source at the pinned revision | Papers | Dated versions | Evidence units | Raw bytes |
| --- | ---: | ---: | ---: | ---: |
| [Gororoba public repository][g] | 53 | 53 | 1,078 PDF pages | 181,230,291 |
| [Nelson physics categorization dataset][n] | 1,154 | 1,147 | 775,250 text passages | 44,143,096 |
| [Nexus text dataset][x] | 77 | 0 | 1,639 text passages | 4,638,383 |

Each paper contributes one file. The legacy dataset includes 897 articles from the atomic physics folder and 33 from optics. Other folders cover clusters, chemical, computational, general and classical physics, education, history and popular physics. An indexed article is a source to examine. Its inclusion does not imply endorsement or formal verification.

## Read a specific paper

The [one-paper reader](../literature/Lookup.md) needs Python 3.11 or later. For PDF text install Poppler’s `pdftotext`. Use `--plan` to inspect the origin, rights and pinned size before fetching anything.

```sh
python3 -m literature lookup 2111.04109v2 --plan
python3 -m literature lookup 2111.04109v2 --text --format pdf --locator p6
python3 -m literature lookup physics/0509155v1 --text --format txt --locator L64-L68
python3 -m literature lookup 2303.01077 --source preprint/2303.01077 --text --locator L109-L142
```

| Reading lead | Scope and assumptions |
| --- | --- |
| [Dereziński and Faupin, *Perturbed Bessel operators*, p. 6, (1.21)–(1.22)](https://arxiv.org/pdf/2111.04109v2#page=6) | For the **unperturbed** Bessel operator, the minimal and maximal realizations agree for `abs(Re m) ≥ 1`. Otherwise the domain quotient has dimension two. The later perturbed analysis has additional hypotheses. |
| [Granet, Dreyer and Essler, p. 4, (1)](https://arxiv.org/pdf/2106.08359v1#page=4) | Finite XY spin chain with anisotropy and transverse field. Pay attention to their Pauli normalization. |
| [Crawford et al., p. 1](https://arxiv.org/pdf/1908.06942v3#page=1) | Estimating Pauli observables with finite sampling error. Keep the number of samples separate from the exact Born probabilities. |
| [Jiao et al., p. 4](https://arxiv.org/pdf/2012.10241v1#page=4) | The working system evolves unitarily while isolated from both reservoirs. The slow-driving condition is an extra assumption. |
| [Zurek, *Quantum Darwinism*, p. 2](https://arxiv.org/pdf/0903.5082v1#page=2) | Pointer states and decoherence as context for the emergence of effectively classical records. |
| [Ouerdane et al., lines 64–68][phase] | Variable phase approach to the scattering length via a Riccati equation. |
| [Chaudhuri et al., line 618][bath] | Start of the discussion of fluctuation and dissipation for a nonequilibrium bath. |
| [Cong, Shi and Zhang, lines 109–142][random] | Theorem 1.2 of the extraction on localization for randomly coupled harmonic oscillators. This is an unversioned text. Check its displayed assumptions in the original paper. |

## Install and verify

Use an existing [metadata catalog](../literature/README.md#reproduce-the-indexed-collection). For a limited replay, select either format or specify the **unversioned** IDs. Each invocation checks only the requested range.

```sh
python3 -m sources.preprints --fetch --format pdf
python3 -m sources.preprints --check --format pdf
python3 -m sources.preprints --fetch --only physics/0509155 2303.01077
python3 -m literature read physics/0509155v1 --locator L64-L68
```

The following stages the entire set, imports it offline and checks the resulting editions.

```sh
python3 -m sources.preprints --stage --cache /path/to/preprints
python3 -m sources.preprints --cache /path/to/preprints --db /path/to/catalog.sqlite
python3 -m sources.preprints --check --cache /path/to/preprints --db /path/to/catalog.sqlite
python3 -m unittest sources.test_preprints
```

- Omit `--cache` to use `literature/.cache/preprints`. The default database is `literature/.cache/quantum.sqlite`. Run `python3 -m sources.preprints --fetch` to combine retrieval and import.
- `--stage` checks file pins and PDF license receipts without opening the database. Import verifies the paper metadata, dated version evidence and article opening. Reruns reuse verified files and skip complete editions. `--force` reparses cached files. `--check` verifies files and editions read-only.
- The archive check `python3 -m sources.verify` includes this manifest. Use `--without-preprints` to omit this collection. Refresh the focused search index after adding documents.

## Selection and evidence

1. We screened the source inventories, excluded already represented IDs and selected 53 PDFs and 1,321 text candidates. Of the latter, 43 exceeded the control character limit, 40 lacked a strong enough match to the catalog and seven had unusable margin stamps. Article revisions can change titles and abstracts, so a failed match alone does not imply a wrong file.
2. All 53 PDFs carry a single distinct, calendar-valid arXiv identifier, revision and date on the first page. Each stamp agrees with its filename and the exact revision in the [archiving project's manifest][receipts]. A separate check of that page matches the normalized title and an author in 52 cases, or at least 200 consecutive normalized alphanumerics of the abstract in one case.
3. Of 1,231 text files, 1,116 match the title and an author, 105 match a long abstract excerpt and ten match a long title plus a dated stamp. The [importer](../sources/preprints.py) checks normal and rotated first-page stamps, including legacy `physics/YYMMNNN` IDs. Only a dated, verified stamp can supply the version. All 84 unversioned extractions remain ineligible for version-specific requests even when the filename contains a version label.
4. A text locator refers to the LF-delimited lines of the repository file. Blank lines and fragmented columns can produce many short passages. A line is not a PDF page. In 1,200 text files the reader visibly marks 24,748 nonprinting characters as U+FFFD, including form feeds. The raw bytes determine the hashes. Use the typeset work for equations and fine details.
5. The 777,967 passages yielded 804 citation rows and 769 distinct identifiers after legacy subject normalization. The one unmatched identifier is preserved as printed. See the [separate review](Citations.md#an-omitted-hyphen-in-a-legacy-preprint) of `condmat/0201100`.
6. Downloads are bounded, one file at a time. The caps are 15 MiB per PDF and 1,500,000 bytes per text. Paths and file types must agree with the registered source. The loader rejects redirects, symlink targets and unexpected sizes. It verifies both the Git blob identifier and SHA-256 before adding an entry to the local cache. Files are data only.

## Rights

The PDF collection includes 50 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) records, one [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/), one [CC0](https://creativecommons.org/publicdomain/zero/1.0/) and one [legacy public-domain link][pd]. These are labels in an independent archive. The importer verifies the exact physical line of the pinned [rights file][receipts], including the PDF hash, byte count, path, article URL, version and license field. The 657,857-byte receipt is cached once. Check the original publication and applicable attribution or other requirements before reuse.

The older and Nexus extractions are publicly accessible on GitHub. No blanket reuse license was verified. The `notice` field for these texts points to the first rights-related source line where detected, in 33 cases. For PDFs this field points into the archive's rights file. No grant is inferred from an empty field. The distributed project includes hashes, bibliographic data and software. Manuscripts, receipts and parsed text remain in the local cache or database.

[g]: https://github.com/Oichkatzelesfrettschen/gororoba-documents-public/tree/03e272c98b401d1293d61ade6392cecad858cd25
[n]: https://github.com/nelsonco/phys_categorizer/tree/3f80e330546e4123b900d7ed19a7e2f39d14340d/physics
[x]: https://github.com/NibidaGhimire/nexus/tree/f95ccef6e4fca9de62a5e7819ffac81142f32601/detection/arxiv_texts
[receipts]: https://github.com/Oichkatzelesfrettschen/gororoba-documents-public/blob/03e272c98b401d1293d61ade6392cecad858cd25/manifest.tsv
[pd]: https://github.com/Oichkatzelesfrettschen/gororoba-documents-public/blob/03e272c98b401d1293d61ade6392cecad858cd25/manifest.tsv#L1998
[phase]: https://github.com/nelsonco/phys_categorizer/blob/3f80e330546e4123b900d7ed19a7e2f39d14340d/physics/physics.atom-ph/0509155v1.txt#L64-L68
[bath]: https://github.com/nelsonco/phys_categorizer/blob/3f80e330546e4123b900d7ed19a7e2f39d14340d/physics/physics.optics/9902037v1.txt#L618
[random]: https://github.com/NibidaGhimire/nexus/blob/f95ccef6e4fca9de62a5e7819ffac81142f32601/detection/arxiv_texts/2303.01077v1.txt#L109-L142
