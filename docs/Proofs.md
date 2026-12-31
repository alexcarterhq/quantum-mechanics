# Author TeX from a proof archive

The [pinned inventory](../sources/proofs.tsv) adds **349 previously unrepresented arXiv papers**. Their texts are concatenated manuscripts in the [cross-theory formal database][archive]. The local index includes the author TeX only. It excludes that archive’s selected proof excerpts, editorial wrappers, comments about difficulty, and compilation records.

| Evidence | Result |
| --- | ---: |
| New papers carrying the quant-ph category | 199 |
| Other papers selected by the catalog’s keyword scan | 102 |
| Additional related papers, including operator and scattering theory | 48 |
| Papers carrying math-ph, including cross-lists in the rows above | 181 |
| Files indexed as manuscript text | 349 |
| Text bytes | 40,870,973 |
| Parsed passages | 133,687 |
| Citation rows / distinct arXiv identifiers | 390 / 375 |

One identifier remains unresolved as printed. The [citation review](Citations.md#a-shortened-identifier-in-the-proof-archive) records a proposed match without modifying the source.

## Connections to the formalization

All links specify a file, commit and line range. The reader’s `--locator` selects an individual parsed block, which may include surrounding text.

| Paper | Source | Relation to Lean |
| --- | --- | --- |
| Casas and Murua, [2604.01026v1](https://arxiv.org/abs/2604.01026v1) | [Lie–Trotter, lines 1184–1188][trotter] and [Strang, lines 1190–1215][strang] | Put A₁ = −iA/ℏ and A₂ = −iB/ℏ for bounded self-adjoint A and B. [`split_error`](../QM/ProductFormula/Trotter.lean) gives the factor 1/2. [`strang_step_error`](../QM/ProductFormula/Strang.lean) gives 1/24 for the A double commutator and 1/12 for the B double commutator. The formal bounds use absolute time and extend to a positive number of steps. |
| Costa Rico, Gondolf and Möbus, [2512.04066v2](https://arxiv.org/abs/2512.04066v2) | [Occupation basis and coherent vectors, lines 180–192][boson] | Compare the joint number basis and finite-support span with [`QM.Boson.ket_orthonormal` and `core_dense`](../QM/Boson/Basis.lean). The one-mode expansion gives the amplitudes in [`QM.Coherent`](../QM/Coherent/State.lean). The paper also studies dissipation. |
| Etienney, Robin and Rouchon, [2501.09607v6](https://arxiv.org/abs/2501.09607v6) | [Lindblad equation, lines 105–119][lindblad] | With H = 0 and a single jump √(γ/2) Z for γ ≥ 0, the dissipator reduces to γ(ZρZ† − ρ)/2. [`QM.Dephasing.master_equation`](../QM/Dephasing.lean) verifies the two-level dynamics entry by entry. |
| D’Ancona, Gao and Zhang, [2609.07464v1](https://arxiv.org/abs/2609.07464v1) | [Wave operators, lines 1309–1323][wave] | Their strong-limit formula agrees with [`QM.WaveOperators.Dynamics.comparison`](../QM/WaveOperators/Limit.lean) at ℏ = 1 with H₀ = −Δ. The theorem about a planar magnetic potential and its Lᵖ bounds is specific to the article. |

## Replay

For one paper without building the full catalog, use the [reader](../literature/Lookup.md).

```sh
python3 -m literature lookup 2604.01026v1 --plan
python3 -m literature lookup 2604.01026v1 --text --locator L1211-L1217
```

For the complete set, [load the catalog](../literature/README.md#reproduce-the-indexed-collection) and run the importer from the repository root.

```sh
python3 -m sources.proofs --fetch
python3 -m sources.proofs --check
python3 -m literature read 2512.04066v2 --locator L180-L182
python3 -m unittest sources.test_proofs
```

To separate download and indexing, run `python3 -m sources.proofs --stage` and then `python3 -m sources.proofs`. Staging checks all three files per article and never opens a database. The later indexing step checks the article text against the local metadata and commits one edition at a time. Use `--only 2512.04066 2604.01026` to select papers by unversioned ID. The default cache is `literature/.cache/proofs`. Use `--cache` and `--db` to choose other locations. Reruns reuse verified files. `--force` reparses cached material and `--check` performs a read-only comparison. The complete replay check in `sources.verify` includes this archive by default. `--without-proofs` skips this collection. The [many-body](ManyBody.md) and [research](Research.md) collections have their own skip options.

## Provenance and limitations

The upstream catalog lists 13,752 distinct arXiv IDs. The selection considered relevant quant-ph and mathematical physics records, related topics in other categories and overlap with the preceding 3,194-edition replay. Subjects include state preparation, dynamics, measurement, many-body systems, spectral analysis and scattering. Among 356 candidate manuscripts checked, 337 had a normalized title and an author name or initials in the opening. Another 12 matched at least 200 contiguous normalized abstract characters. Seven failed these independent checks and were omitted. A revised article may have a different title or abstract.

Each record pins the Git blob ID, byte length and SHA-256 for the following three files. The verified cache occupies 42,427,583 bytes before filesystem overhead.

- `sources/<code>/source0.tex` contains concatenated TeX. For example, [the Lindblad source][lindblad] combines multiple author files. The importer treats TeX as text and never executes it.
- `sources/<code>/provenance.json` identifies the arXiv version, article, origin class and the SHA-256 of the matching manuscript. The [acquisition code](../sources/proofs.py) verifies those values. The archive’s file paths are checked against the expected paths derived from the manifest.
- `licenses/arxiv-<id>-CC-BY-4.0.txt` gives attribution, version and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) terms, as in [this notice][notice]. These are the archive’s article-level statements. They do not establish rights for unrelated figures or the entire repository.

The author files may have been rearranged or edited when concatenated. Figures, manuscript dependencies and external bibliography files can be absent. A version marked `archive_provenance` records the archive’s evidence. No direct comparison with the corresponding arXiv source tarball was possible. A text match alone cannot establish the scientific correctness of a claim.

[archive]: https://github.com/AlexenderSokolov/cross-theory-formal-database/tree/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus
[trotter]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/197630/source0.tex#L1184-L1188
[strang]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/197630/source0.tex#L1190-L1215
[boson]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/190307/source0.tex#L180-L192
[lindblad]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/171688/source0.tex#L105-L119
[wave]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/209630/source0.tex#L1309-L1323
[notice]: https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/licenses/arxiv-2501.09607-CC-BY-4.0.txt
