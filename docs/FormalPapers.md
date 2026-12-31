# Finding related external Lean formalizations

The [crosswalk](../sources/formalizations.jsonl) links 132 articles to 1,307 Lean files in Google DeepMind’s [Formal Papers](https://github.com/google-deepmind/formal-papers) repositories. It is a reading and reuse guide. **No external theorem counts as a verified local proof.** The guide adds no manuscripts to the SQLite catalog, no Lean imports and no dependencies.

## Search offline

```sh
python3 -m sources.formalizations --summary
python3 -m sources.formalizations --near QM.ProductFormula --featured
python3 -m sources.formalizations --id 2310.13296v3
python3 -m sources.formalizations --module QuantumZeno
python3 -m sources.formalizations --area thermal --standard-only
python3 -m sources.formalizations "oscillator" --limit 2 --offset 0
```

The title and external module filters match case-insensitive substrings. A local subject such as `QM.Wave` includes submodules. An explicit arXiv version selects the package targeting that exact version. Results with reviewed declaration anchors appear first, followed by the remaining packages in arXiv ID order. The default page contains four packages. Use `next_offset` to continue. A module filter narrows the displayed file links. Aggregate counts and the optional representative theorem still refer to whole packages. Area counts overlap.

With an existing catalog, the following command checks each selected title against the active article and lists the local editions available to read. Omit `--coverage` to see all matches or use `without-text` to prioritize future reading access. An edition linked by article ID can be a different version or a transcription. Compare its revision before matching a theorem to the paper.

```sh
python3 -m sources.formalizations --db literature/.cache/quantum.sqlite --coverage with-text
```

## Where to start

Each link in the third column opens a pinned line of **external** code. The nearby project module gives the subject to compare. A shared subject says nothing about equivalence of theorem statements. These 13 examples were inspected at source level.

| Article | Local subject | External declaration | Scope to check |
| --- | --- | --- | --- |
| [2310.13296v3](https://arxiv.org/abs/2310.13296v3) | [QM.ProductFormula](../QM/ProductFormula.lean) | [`trotter_product_formula_strong`](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2310.13296/Papers/arxiv_2310_13296/TrotterFormula.lean#L489) | Strong Trotter limit for each vector. Verify self-adjointness of both operators **and of their sum** on the intersection domain. Essential self-adjointness on a core alone would need an additional argument. |
| [2409.06469v1](https://arxiv.org/abs/2409.06469v1) | [QM.Zeno](../QM/Zeno.lean) | [`tendsto_zenoProd`](https://github.com/google-deepmind/formal-papers-2024/blob/fa87d36320a2618e0579d4e98164f5dd451ec118/arxiv/2409.06469/Papers/arxiv_2409_06469/QuantumZeno.lean#L383) | Strong Zeno limit for a contraction whose powers converge strongly to the specified map. The generator is bounded and time is nonnegative. |
| [2309.00335v4](https://arxiv.org/abs/2309.00335v4) | [QM.Dephasing](../QM/Dephasing.lean) | [`unique_isNESS_and_posDef`](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2309.00335/Papers/arxiv_2309_00335/MainTheorem.lean#L314) | In finite dimension, a Hermitian Hamiltonian and jumps generating the full algebra together with the effective Hamiltonian give strict positivity and uniqueness **if** a steady state exists. Check existence separately. |
| [2211.13372v3](https://arxiv.org/abs/2211.13372v3) | [QM.Thermal](../QM/Thermal.lean) | [`strong_subadditivity`](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2211.13372/Papers/arxiv_2211_13372/StrongSubadditivity.lean#L369) | Strong subadditivity for a tripartite density matrix. The subsystem indices are parenthesized as (A × B) × C. |
| [2603.17553v1](https://arxiv.org/abs/2603.17553v1) | [QM.Boson](../QM/Boson.lean) | [`inner_evalBosonPoly_eq_star`](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2603.17553/Papers/arxiv_2603_17553/FockSpace.lean#L1206) | Adjoint identity for bosonic polynomials on finite kets in the Jaynes–Cummings state space. An operator-domain closure theorem would be another step. |
| [2605.04598v1](https://arxiv.org/abs/2605.04598v1) | [QM.Boson](../QM/Boson.lean) | [`hoppingH_dimerBasisKet_eq_sum`](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2605.04598/Papers/arxiv_2605_04598/Dimer.lean#L413) | Action of hopping on a two-site basis vector as a finite sum indexed by a fixed total occupation k. |
| [2402.07842v1](https://arxiv.org/abs/2402.07842v1) | [QM.Wave.Oscillator](../QM/Wave/Oscillator.lean) | [`robertson_schrodinger_coherentState`](https://github.com/google-deepmind/formal-papers-2024/blob/fa87d36320a2618e0579d4e98164f5dd451ec118/arxiv/2402.07842/Papers/arxiv_2402_07842/LadderAndVariances.lean#L1232) | Robertson–Schrödinger equality including the covariance term for coherent states with positive mass and ℏ and absolute coupling below ω. |
| [2205.00170v1](https://arxiv.org/abs/2205.00170v1) | [QM.Tomography](../QM/Tomography.lean) | [`span_qubitProj_eq_top`](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2205.00170/Papers/arxiv_2205_00170/QubitTomography.lean#L642) | A specified set of qubit projectors spans the complex matrix space. Compare the projectors and fields before using the reconstruction argument. |
| [2502.15615v3](https://arxiv.org/abs/2502.15615v3) | [QM.Lueders](../QM/Lueders.lean) | [`cor_impossibility_one_dim_counterexample`](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2502.15615/Papers/arxiv_2502_15615/MainResults.lean#L1081) | The one-dimensional counterexample is useful for checking dimension hypotheses in a no-go claim. Read the package’s formalization notes for further qualifications. |
| [2207.01604v1](https://arxiv.org/abs/2207.01604v1) | [QM.SpeedLimit](../QM/SpeedLimit.lean) | [`two_le_inv_quantumUncertainty_of_momentsCondition`](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2207.01604/Papers/arxiv_2207_01604/QuantumSpeedLimit.lean#L985) | A lower bound of 2 on inverse uncertainty under a moments condition and strict positivity of the uncertainty. |
| [2301.11388v2](https://arxiv.org/abs/2301.11388v2) | [QM.WaveOperators](../QM/WaveOperators.lean) | [`tendsto_nuclearENorm_birmanSchwingerDirichletOp_trunc`](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2301.11388/Papers/arxiv_2301_11388/FreeResolventFactor.lean#L735) | Nuclear-norm convergence of truncated Dirichlet Birman–Schwinger operators for integrable potentials and spectral parameter in the open upper half-plane. |
| [2003.03475v1](https://arxiv.org/abs/2003.03475v1) | [QM.Scattering](../QM/Scattering.lean) | [`betaCritical_robin`](https://github.com/google-deepmind/formal-papers-2020/blob/de9e00702beb677229bd1134aabfdf49be910caf/arxiv/2003.03475/Papers/arxiv_2003_03475/OneDimDelta.lean#L1452) | Zero Robin critical coupling for a delta interaction at a positive position on the half-line. Compare the precise boundary convention. |
| [2101.05571v1](https://arxiv.org/abs/2101.05571v1) | [QM.Spectral](../QM/Spectral.lean) | [`flatSpectrum_eq_infiniteMultiplicity_eigenvalues`](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2101.05571/Papers/arxiv_2101_05571/SpectralDecomposition.lean#L1409) | Flat spectrum as infinite-multiplicity eigenvalues of a periodic magnetic graph operator in dimension at least one. |

## Evidence and limits

* We selected these packages by topic from 684 candidates identified through public repository inventories and article metadata. This is a curated sample. For every selected ID the index records the local catalog title, a manual subject mapping and one revision of the matching `google-deepmind/formal-papers-YYYY` repository. The package root is `arxiv/ID`. Git tree entries supply file names and Git blob IDs under `Papers/arxiv_YYMM_NNNNN/`.
* The source version, article license and reported package status come from each pinned `formalization.yaml`. The `notes` field, when present, points to the README’s “Formalization Notes” heading. The three metadata files and the 13 highlighted Lean files were checked against their Git blob IDs. Most remaining Lean entries were inventoried by path and blob ID only.
* All 132 packages report zero `sorry` entries and zero `sorry_in_definitions`. The `--standard-only` filter retains 131 whose reported axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`. Package `2603.15301` additionally reports `PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds`. Package metadata gives no proof that an individual theorem uses or avoids a particular axiom. The [upstream project](https://github.com/google-deepmind/formal-papers/blob/main/README.md) describes AI generation and dependencies on assumed results.
* The external Lean code carries Apache-2.0 project metadata. The `source_license` field refers to the underlying article. See the [upstream licensing guidance](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md#licensing--raw-sources). Check attribution, dependency licenses and the article itself before reusing anything. Author endorsement cannot be inferred from an entry.
* The packages target Lean 4.36.0. This project currently uses [its own toolchain](../lean-toolchain). Before porting a result, compare definitions, domains, hypotheses, normalizations and the target article version. Review imports and any extra axioms. Compile the port in this project and check `#print axioms` on the local result.

## Check a local copy without running external code

Supply the package directory from a matching checkout. For example, the Trotter package uses the revision in the `--id 2310.13296` result links.

```sh
python3 -m sources.formalizations --id 2310.13296v3 \
  --check-package /path/to/formal-papers-2023/arxiv/2310.13296 --summary
python3 -m unittest sources.test_formalizations
```

The checker reads `README.md`, `formalization.yaml`, `lean-toolchain` and each recorded Lean file, with a 16 MiB bound per file. It compares Git blob IDs to the index, checks the pinned metadata fields, and verifies the displayed anchors when present. It ignores unlisted files. It runs neither Git nor Lean and makes no network requests. File identity alone cannot establish mathematical correctness.
