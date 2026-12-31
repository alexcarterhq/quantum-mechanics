# Physics papers in research datasets

The [manifest](../sources/research.tsv) identifies **107 additional arXiv papers** relative to the 5,370-edition catalog. Eighty carry quant-ph, including cross-lists, and 27 match the physics keyword scan. Each paper contributes one file. A search of earlier editions by arXiv ID found no duplicate. This is a topical sample of three public repositories.

| Pinned repository | Files | Reading coordinates | Version evidence |
| --- | ---: | --- | --- |
| [dabi-team/someData][dabi] | 85 | Text extraction lines | 77 first-page stamps, 8 unknown |
| [MLPgroup/Derivation-Tree][tree] | 14 | LaTeXML fragments | All unknown |
| [G4ng-of-Four/arxiv-search-engine][search] | 8 | LaTeXML fragments | All unknown |

The 16,933,298 input bytes yielded 78,624 passages and 479 citation occurrences. All 425 distinct cited identifiers resolve in the metadata snapshot. An identifier match cannot establish that an article is complete or that a reference points to the intended work.

## Read a passage

The [one-paper reader](../literature/Lookup.md) can fetch the selected article and its metadata independently of the full collection. Use a bare ID for third-party HTML. The reader refuses to substitute it for a requested arXiv revision or a direct arxiv.org HTML URL.

```sh
python3 -m literature lookup 2406.07305 --plan
python3 -m literature lookup 2406.07305 --text --source research/2406.07305 --locator '#S4.p5.16'
python3 -m literature lookup 1912.00206v2 --text --format txt --locator L91-L94
```

| Source | Local locator | What to check |
| --- | --- | --- |
| [Jokinen et al. on broadcasting][jokinen] | `#S4.p5.16` | An instrument implements an effect through its adjoint at the identity. Compare [`QM.Dilation.Observable.branch_trace`, `trace_preserving` and `implemented`](../QM/Dilation/Instrument.lean) for the finite-outcome square-root instrument on a Hilbert space. The paper also gives a repeatability criterion. General POVMs need not satisfy it. |
| [Jokinen et al.][jokinen] | `#Thmtheorem1.p1.4` | Theorem 1 relates a set of fixed states of an entanglement-breaking channel to broadcastability with all observables. |
| [Suau et al. on qubit tomography][suau] | `L310-L336` | Bloch vectors and projection measurements. The text extraction scrambles fractions. Compare [`QM.Tomography.bloch_ball` and `born_density`](../QM/Tomography.lean) for exact formulas. |
| [Frye and Hutson on scattering resonances][frye] | `L91-L94` | Single open channel, isolated narrow resonance and the Breit–Wigner phase shift. |
| [Ticknor on dipolar scattering][ticknor] | `#S0.E6` | Born cross section for a two-dimensional partial wave. Its geometry and potential matter when comparing scattering formulas. |
| [Yang and Hou on squeezed states][yang] | `#S2.E2` | Two-mode squeeze operator with opposite-mode annihilation and creation pairs. |
| [Hsiang and Hu on atom–field interactions][hsiang] | `#S5.SS1`, `#S5.SS4` | Quantum Langevin equation and energy flow balance for radiation in four-dimensional Minkowski spacetime. |
| [Varma and Cohen on work][varma] | `#S2.p2`, `#S2.p2~2` | Distinguish the change in system energy from the distribution of energy lost by an oscillator acting as the agent. |

Use the bare arXiv ID and the locator to select a passage. The links above identify the stored source bytes. The suffix `~2` distinguishes a second passage sharing the HTML anchor. These are reading leads. A link alone does not certify an equation or a Lean result.

## Reproduce the sample

From the repository root, stage the files once. Then run the importer against a catalog containing the corresponding [paper metadata](../literature/README.md#reproduce-the-indexed-collection).

```sh
python3 -m sources.research --stage
python3 -m sources.research
python3 -m sources.research --check
python3 -m literature read 2507.09977 --source research/2507.09977 --locator '#S2.p2~2'
python3 -m unittest sources.test_research sources.test_manybody
```

- `--stage` verifies cached and missing files without opening a database. The default cache is `literature/.cache/research`. For a single combined download and import, run `python3 -m sources.research --fetch`.
- `--cache PATH` and `--db PATH` select independent destinations. `--only 1912.00206 2406.07305` restricts any mode to those IDs, without version suffixes.
- Reruns verify existing files and skip installed editions. Each import commits one complete paper. `--force` reparses the local copies. `--check` verifies the copies and stored editions read-only. `python3 -m sources.verify --without-research` omits this collection from the full catalog check.
- Refresh the focused search index after adding documents. The reader works directly against the catalog.

## Evidence and limitations

1. We screened metadata for physics, checked earlier holdings and reviewed candidate titles. Of 109 files examined, two had unusable text. The extraction of 2102.12427 exceeded the control-character limit and 2208.02104 lacked adequate word separation.
2. The [importer](../sources/research.py) restricts each repository to approved directories and filenames. A single HTTPS download from a pinned GitHub revision is bounded by the declared size plus one byte, with a 3 MiB file limit. The loader checks the Git blob ID and SHA-256 before publishing a local file. It refuses redirects and symlink targets. HTML is read as data, without executing scripts or retrieving linked resources.
3. For 101 papers, the opening matches the normalized title and an author. The other six match at least 200 consecutive normalized alphanumerics of the abstract. A filename or embedded link alone is insufficient.
4. The text importer reads the first extracted page up to its form feed. A rotated margin can appear as a reversed column of single characters. The importer reconstructs this column only to check a dated arXiv stamp. The date must be valid and the identifier must agree. The retrieved bytes keep the exact original column order. All eight search-dataset filenames carry a version suffix, but the ar5iv links in their headers are unversioned. A lookup therefore reports no verified version for these renderings.
5. Plain text retains the GitHub line numbers. Across the 85 extractions, 1,735 nonprinting characters including form feeds are shown as U+FFFD. The manifest pins the count per file and hashes the raw bytes. Some equations, multi-column readings and characters in the HTML are also imperfect. Check mathematical expressions in the typeset source.

## Access and rights

The three repositories were publicly readable on GitHub. No dataset-wide permission to republish the papers was verified. Each article retains its own terms. The project ships the reader, source locators and integrity data. Manuscripts, extractions and database rows stay in a local research cache.

The `license` field here points to the first detected rights-related line in each extracted text. A blank field means this detector found no notice. The [1608.08726][r1] and [2105.11351][r2] notices include a BY-NC URL alongside broader attribution wording. [1811.05871][r3] credits the Optical Society of America. [2204.00710][r4] discusses US government contributions. These cues are for review, and the software does not infer a reuse license from them. Check the original article and applicable version-specific terms before any further use.

[dabi]: https://github.com/dabi-team/someData/tree/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data
[tree]: https://github.com/MLPgroup/Derivation-Tree/tree/79da7d8ae5cf332f645529dfc8a9088b7e3060d1/articles
[search]: https://github.com/G4ng-of-Four/arxiv-search-engine/tree/8505b29f971f228e5f94b8e92ad3fe9093bf514a/candidate_corpus/html
[jokinen]: https://github.com/G4ng-of-Four/arxiv-search-engine/blob/8505b29f971f228e5f94b8e92ad3fe9093bf514a/candidate_corpus/html/2406.07305v1.html
[suau]: https://github.com/dabi-team/someData/blob/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data/Software/2205.02483.txt#L310-L336
[frye]: https://github.com/dabi-team/someData/blob/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data/AR/1912.00206.txt#L91-L94
[ticknor]: https://github.com/MLPgroup/Derivation-Tree/blob/79da7d8ae5cf332f645529dfc8a9088b7e3060d1/articles/0908.0155.html
[yang]: https://github.com/MLPgroup/Derivation-Tree/blob/79da7d8ae5cf332f645529dfc8a9088b7e3060d1/articles/1510.00770.html
[hsiang]: https://github.com/G4ng-of-Four/arxiv-search-engine/blob/8505b29f971f228e5f94b8e92ad3fe9093bf514a/candidate_corpus/html/1910.11527v1.html
[varma]: https://github.com/G4ng-of-Four/arxiv-search-engine/blob/8505b29f971f228e5f94b8e92ad3fe9093bf514a/candidate_corpus/html/2507.09977v1.html
[r1]: https://github.com/dabi-team/someData/blob/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data/AR/1608.08726.txt#L95-L98
[r2]: https://github.com/dabi-team/someData/blob/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data/AR/2105.11351.txt#L93-L97
[r3]: https://github.com/dabi-team/someData/blob/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data/AR/1811.05871.txt#L73
[r4]: https://github.com/dabi-team/someData/blob/74b8f4f141f9dcc58f17d6f1f6c3408ad7c3a170/data/Software/2204.00710.txt#L1624-L1628
