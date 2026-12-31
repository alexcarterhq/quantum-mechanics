# Open TeX sources from Quantum

[Quantum’s publishing software][tree] includes source files used to test
arXiv imports. The [inventory](../sources/publisher.tsv) covers all 16
`quant-ph` manuscripts in that directory at the pinned revision. It adds
16 distinct papers to the original 2,042-edition library. Each source
matched its catalog title and at least one full author name. The result
has 35 TeX files, nine bibliography files and 3,901 searchable passages.

## Three connections to the formalization

| Article and local source | Exact location in the cached edition | Physics and Lean |
| --- | --- | --- |
| [Classical and quantum speed limits](https://arxiv.org/abs/1902.02110v6) · `publisher/1902.02110` | `Classical_and_quantum_speed_limits_1406b.tex`, `L55-L58` and `L213-L216` | The Mandelstam–Tamm overlap and survival bounds. [`QM.Spectral.mandelstam_tamm` and `QM.Spectral.survival`](../QM/SpeedLimit/Spectral.lean) use a normalized vector in the self-adjoint generator’s domain. The cosine-squared bound requires ΔE · \|t\| / ℏ ≤ π/2. |
| [Locally Maximally Entangled States of Multipart Quantum Systems](https://arxiv.org/abs/1801.03508) · `publisher/1801.03508` | `LME_revision.tex`, `L106-L128` | The equal-amplitude Bell sum has uniformly mixed one-party reductions. [`QM.Composite.bell_coordinates` and `pair_reduced`](../QM/Entanglement.lean) identify the two-dimensional example and compute its right partial trace. |
| [Divisibility of qubit channels and dynamical maps](https://arxiv.org/abs/1812.11437v3) · `publisher/1812.11437` | `paper.tex`, `L712-L715` and `L287-L293` | The Pauli mixture and Lindblad generator specialize to phase flips. [`QM.Dephasing.channel_apply` and `master_equation`](../QM/Dephasing.lean) take the identity weight (1 + exp(−γt))/2 and generator γ(ZρZ − ρ)/2 for a physical rate γ ≥ 0. |

These links identify particular formulas and examples. Each Lean declaration
has its own hypotheses. The articles also discuss results outside those scopes,
including limits for mixed states and the classification of channel divisibility.

## Replay and inspect

After [loading the metadata](../literature/README.md#reproduce-the-indexed-collection),
run the following from the repository root.

```sh
python3 -m sources.publisher --fetch
python3 -m sources.publisher --check
python3 -m literature search 'Mandelstam' --scope passages --source publisher/1902.02110
python3 -m unittest sources.test_publisher
```

`--fetch` downloads missing files sequentially into `literature/.cache/publisher`.
The manuscripts occupy 12,379,251 bytes before unpacking. The 269-byte
license is checked separately. Omit `--fetch` for offline replay. Each paper
commits independently, so repeating a command after an interruption is safe.
`--check` verifies the cached inputs and installation records read-only.
Restrict any operation with `--only 1902.02110 1801.03508`. Pass `--db PATH`
and `--cache DIRECTORY` for alternate locations.

## Edition evidence and reuse

The [publisher’s license][license] covers these fixtures under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Copyright stays
with the original holders. When reusing material, credit its authors and
source, link the license, and identify any changes. This repository publishes
checksums and indexing code. Raw manuscripts stay in the local cache.

Fourteen filenames include a version. `1610.06169` and `1801.03508` have
no version label. The filename records the publisher’s designation. The
[importer](../sources/publisher.py) verifies the archived bytes and the paper’s
identity without claiming byte-for-byte agreement with the live arXiv edition.
The [publisher’s download script][script] documents the provenance of these
fixtures. Replay uses only pinned GitHub files.

The importer checks the compressed or plain file length and SHA-256, then a
second digest over sorted paths and file hashes. It accepts one plain TeX file
and 15 gzip-compressed tar archives. It reads them in memory without executing
TeX or extracting archive members to disk. Each download is capped at 3 MiB,
each expanded archive at 16 MiB and each archive at 128 members. It rejects
absolute paths, traversal, links, special files and duplicate names. Figures
and class files are outside the text index.

- `2202.11338` contains a LaTeX document named `main.txt`. Its paths and line numbers are preserved.
- `1801.03508` uses a Latin-1 accent in the bibliography of `LME_revision.tex`.
- `2006.01273` retains `bibliography.bib`. The generated `main.bbl` duplicates it and contains mixed encodings.
- `2006.12475` includes unrelated class documentation in `quantumarticle.tex`, which is skipped.
- `2107.12944` includes a second draft, `multiparameter.tex`. Only `separableLHS_v2.tex` matches the catalog title.

[tree]: https://github.com/quantum-journal/o3po/tree/6796426903430536fa8f78709b397fd85459c47f/tests/resources/arxiv
[license]: https://github.com/quantum-journal/o3po/blob/6796426903430536fa8f78709b397fd85459c47f/tests/resources/arxiv/license.txt
[script]: https://github.com/quantum-journal/o3po/blob/6796426903430536fa8f78709b397fd85459c47f/tests/resources/arxiv/downloadsource.sh
