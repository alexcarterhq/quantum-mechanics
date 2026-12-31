# Additional quantum manuscripts and transcriptions

The [inventory](../sources/archives.jsonl) contains **104 distinct arXiv papers**
with a `quant-ph` category. Each paper has one indexed edition, either archived
TeX, a PDF or a converted English Typst text. The [importer](../sources/archives.py)
verified 169 files totaling 142,867,369 bytes. No paper ID or file digest
overlapped the other collections at the time of the replay.

| Edition and host | Papers | Files | Passages | Citation occurrences |
| --- | ---: | ---: | ---: | ---: |
| [Arxivs][algebra], TeX | 10 | 27 | 3,950 | 176 |
| [Physics corpus][physics], TeX | 2 | 4 | 1,229 | 11 |
| [Quantum-Papers][qml], PDF | 19 | 19 | 380 | 221 |
| [QuantumPapers][qaoa], PDF | 27 | 27 | 452 | 165 |
| [Physics corpus][physics], derived Typst | 46 | 92 | 23,778 | 1,677 |
| **Total** | **104** | **169** | **29,789** | **2,250** |

PDF passages are nonempty pages. The other rows count text blocks, including
bibliographies. The 2,250 occurrences refer to 1,745 distinct identifiers,
all present in the December 29 metadata snapshot. Multiple mentions of one
identifier within a single passage count once, and self-citations are excluded.

## Connections to the formalization

These references use the archived TeX files and dated PDF editions.

| Topic | Source and locator | Relation to Lean |
| --- | --- | --- |
| Oscillator spectrum | [2109.08033, lines 317–331][ladder] and [373–390][levels] | In dimensionless units the Hamiltonian is H = a†a + 1/2. The paper recovers E = n + 1/2 in the infinite-order limit of its positivity constraints. [`QM.Wave.Oscillator.eigenvalue_iff`](../QM/Wave/Oscillator.lean) characterizes the same levels with the factor ℏω restored. The Lean proof uses an energy basis. |
| Ground-state fluctuations | [1303.0733, lines 702–726][optomechanics] | The mechanical mode has zero-point energy ℏΩ/2 and vacuum position variance ℏ/(2mΩ). Compare [`zero_point_bound`](../QM/Wave/Oscillator.lean) and [`QM.Coherent.position_variance_integral`](../QM/Coherent/Moments.lean) at coherent amplitude α = 0, with [`lengthScale`](../QM/Coherent/Motion.lean) as the standard deviation. |
| Driven two-level atom | [2202.09372v1, p2, Eq. (1)](https://arxiv.org/pdf/2202.09372v1#page=2) | For one atom, the pair interaction vanishes. Zero detuning and phase with constant Rabi frequency ω give H = ℏωX/2, the Hamiltonian of [`QM.Spin.hasDerivAt_psi`](../QM/Spin.lean). |
| Rabi oscillations | [2104.10866v2, p2, Eq. (1)](https://arxiv.org/pdf/2104.10866v2#page=2) | The experiment fits a decaying sinusoid. Setting the decay rate to zero, C = A = 1/2, f = ω/(2π) and the phase to −π/2 gives (1 − cos(ωt))/2 as in [`QM.Spin.prob_zMinus_psi_cos`](../QM/Spin.lean). |

The paper-specific numerical bootstrap method, many-atom optimization problem
and experimental fitting procedures remain outside these theorem statements.

## Replay

Load the [arXiv metadata](../literature/README.md#reproduce-the-indexed-collection)
and install Poppler’s `pdftotext`. From the repository root, run

```sh
python3 -m sources.archives --fetch
python3 -m sources.archives --check
python3 -m literature search 'Bootstrap analysis in harmonic oscillator' --scope passages --source archive/2109.08033
python3 -m literature search 'zero-point fluctuation amplitude' --scope passages --source archive/1303.0733
python3 -m unittest sources.test_archives
```

Use `--only 2109.08033 1303.0733` for the two TeX examples above. Omit
`--fetch` to use only the local cache. Each verified edition is committed
separately, so rerunning the command resumes a partial import. The default
cache is `literature/.cache/archives`. Pass `--cache DIRECTORY` or `--db PATH`
to use other locations. The read-only `--check` verifies the cache, source
identity and installed edition. For an offline reparse, use `--force`.

The cache uses a flat list of Git blob IDs. Each missing file is fetched from
a pinned revision with redirects disabled. Maximum sizes are 32 MiB for a
PDF and 2 MiB for a text edition. File length, Git blob ID and SHA-256 must
all match before the cache entry is published. The edition hash also binds
each logical filename to its SHA-256. The programs never execute TeX, Typst,
macros or scripts from the archives. Text blocks preserve source line numbers,
and PDF page numbers count from the start of the file.

## Evidence and limitations

* **TeX.** All 12 submissions have an arXiv identifier in their folder name
  and a matching normalized title near the start of the actual text.
  TeX and bibliography files are indexed without figures or style files.
  Original submission versions remain unknown.
* **PDF.** Thirty-one have a dated arXiv stamp. Fourteen have a matching
  title and byline on page one. The remaining PDF, `2511.07092`, has a
  cover sheet. Its second page matches the title, author names and an
  uninterrupted run of 200 normalized abstract characters. For the 15
  undated copies the importer leaves the arXiv version blank. The candidate
  `2305.17979` was excluded because the group byline in the metadata could
  not be confirmed and the abstract differed.
  Poppler reported missing internal PDF cross-references while extracting
  `2108.01039`, `2202.09372`, `2206.14507` and `2306.09198`. It returned
  success and readable text for each. Check the PDF when layout matters.
* **Converted text.** The 46 Typst editions are secondary transcriptions.
  Each uses `main.typ` as plain text and includes `refs.bib`. The upstream
  [inventory][csv] maps its path to the arXiv identifier. Forty-four titles
  match directly. For `2201.09478` and `2204.00276`, the normalized abstract
  supplies a 200-character match. The TeX for `2001.01722` contains malformed
  UTF-8 in the bibliography, so only the converted edition was indexed.
  Authors, equations, figures and reference fields can change in conversion.
  Check any mathematical claim against the original source before citing it.

The upstream inventory’s abbreviated SHA-1 values differ from all 46
current Typst files. The repository records [whitespace edits][style]
and [typesetting changes][typesetting] after the [inventory commit][initial].
The importer uses the CSV only for identity and location. It checks the
full Git blob ID and SHA-256 of each file at the pinned revision independently.

The PDF for `2511.07092` carries a [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
notice. The other entries carry `source-terms` or `arxiv-copy` labels.
Public availability and software licenses for repository tools do not
establish general redistribution rights for the manuscripts. The repository
ships the inventory and verification code. Obtain the texts locally for
research and check the terms of each edition before reuse.

[algebra]: https://github.com/qkwang98/Arxivs/tree/b6ca03de732f500edc83f580c76599d3df100f87
[physics]: https://github.com/m-rui001/physics-typst-corpus/tree/97029c1e0098d287bdd73ccba964bb88a11e8dae
[qml]: https://github.com/sssshish/Quantum-Papers/tree/6a1c1512414ea91cf322c8f9a28f99ef152ffcf3
[qaoa]: https://github.com/shishunyoung/QuantumPapers/tree/17969da4177639cc97db095fb7e45a1c5b264cdd
[ladder]: https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/2109.08033/src/hepv5.tex#L317-L331
[levels]: https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/2109.08033/src/hepv5.tex#L373-L390
[optomechanics]: https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/1303.0733/src/rmpv100_final.tex#L702-L726
[csv]: https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/MANIFEST.csv
[style]: https://github.com/m-rui001/physics-typst-corpus/commit/39c17dd4fcf7100390219358a651953167a461c0
[typesetting]: https://github.com/m-rui001/physics-typst-corpus/commit/130a71e4c6461c106ffb0b23eb5c4bfecadf8392
[initial]: https://github.com/m-rui001/physics-typst-corpus/commit/9a0d6b1c17f70e56135f428c91c5efa8c05b97d2
