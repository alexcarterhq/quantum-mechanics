# Laboratory papers and curated public PDFs

The [inventory](../sources/labs.tsv) adds **84 distinct arXiv papers**
across 1,275 nonempty PDF pages. Of these, 79 have a `quant-ph` category.
Five matched the broader [reading criteria](../literature/README.md).
The archive contains 224 page-level references to 195 distinct arXiv IDs.
The total size of the pinned PDFs is 187,144,042 bytes.

| Host | Provenance | Papers | Pages | Dated arXiv stamps | DOIs recorded |
| --- | --- | ---: | ---: | ---: | ---: |
| [Kwiat Lab][kwiat] | Research group | 34 | 347 | 1 | 24 |
| [Bose Research Group][bose] | Research group | 12 | 153 | 0 | 12 |
| [Princeton Quantum Architecture][princeton] | Research group | 3 | 74 | 3 | 0 |
| [M. P. Anantram][anantram] | Research group | 2 | 34 | 0 | 2 |
| [Quantum characterization bibliography][gates] | Curated public PDFs | 33 | 667 | 29 | 0 |

## Gate control and decoherence

Each page number counts from the beginning of the PDF. The [Lean spin
model](../QM/SpeedLimit/Spin.lean) and [dephasing channel](../QM/Dephasing.lean)
cover specific cases. The experimental protocols, device simulations and
optimization algorithms are additional reading.

| Physics | Pinned source and locator | What the passage establishes |
| --- | --- | --- |
| Resonant spin flip | [0901.0534v3, p2](https://arxiv.org/pdf/0901.0534v3#page=2), Eqs. (3–4) and the paragraph following them | In the rotating-wave model, remove coupling to level 2, set detuning and the y quadrature to zero, and take a constant x drive ω. This gives H = ℏωX/2. A π pulse flips the qubit up to phase. `QM.Spin.transverse_overlap` and `earliest_flip` establish the overlap and first orthogonalization for this drive. |
| Closed and open gate objectives | [1902.11284v6, p4](https://arxiv.org/pdf/1902.11284v6#page=4), Eqs. (1–3), and [p14](https://arxiv.org/pdf/1902.11284v6#page=14) | The closed-system formulation drives a state by a time-dependent Hamiltonian. The open-system formulation evolves density matrices with a Liouvillian. The √iSWAP example tracks three weighted density matrices. |
| Dephasing versus energy relaxation | [1904.06560v5, p14](https://arxiv.org/pdf/1904.06560v5#page=14), Eqs. (42–44) | For exponential decays Γ₂ = Γ₁/2 + Γφ. Set Γ₁ = 0, detuning δω = 0 and Γφ = γ. Populations stay constant and off-diagonal entries acquire exp(−γt). `QM.Dephasing.populations` and `coherence` handle this specialization for arbitrary qubit density matrices. The reference starts with a pure state. |
| Readout errors | [2009.09866v4, p3](https://arxiv.org/pdf/2009.09866v4#page=3), Eq. (4) | The probability of reporting outcome zero is the weighted sum of the three level populations, with weights given by the reporting probabilities for each prepared level. This is a concrete case of classical processing after measurement. |

The lab collection gives independent examples. In [QuantumDynamics.jl,
p6, Eq. (10)](https://doi.org/10.1063/5.0151483) (`lab/2303.11781`),
choose zero Hamiltonian and a single jump operator √(γ/2) Z for γ ≥ 0.
Since Z² = I, the dissipator reduces to γ(ZρZ − ρ)/2 as in
`QM.Dephasing.master_equation`. In the [Kwiat group’s Bell experiment,
p3, Eq. (5)](https://doi.org/10.1103/PhysRevX.5.041052) (`lab/1506.01649`),
the CHSH combination E₁₁ + E₁₂ + E₂₁ − E₂₂ agrees with [`QM.Bell.chsh`](../QM/Bell.lean).
The passage gives the local bound 2 and the quantum bound 2√2.

## Replay and lookup

After [loading the metadata](../literature/README.md#reproduce-the-indexed-collection),
install Poppler’s `pdftotext` if necessary and run from the repository root.

```sh
python3 -m sources.labs --fetch
python3 -m sources.labs --check
python3 -m literature search 'pulse' --scope passages --source lab/0901.0534
python3 -m literature search 'tomography' --scope passages --source lab/quant-ph/0303038
python3 -m unittest sources.test_labs
```

The source key is `lab/` plus the unversioned identifier for either provenance.
For example, `lab/quant-ph/0303038` indexes `quant-ph-0303038.pdf`. The
original repository path is in the inventory’s `path` column. Page locators
are `p1`, `p2` and so on. Use the PDF to check mathematical symbols and column
order because text extraction can distort both.

Use `--only 0901.0534 1904.06560` for a subset. The default cache is
`literature/.cache/labs`. Pass `--cache DIRECTORY` and `--db PATH` for alternate
locations. Fetches proceed one file at a time, with a 12 MiB limit per file.
The [importer](../sources/labs.py) verifies byte length, Git blob identity
and SHA-256 before publishing a cached file. It commits each PDF separately,
so an interrupted replay can resume. Omit `--fetch` to use the cache offline.
`--check` verifies the cache, page evidence and database records read-only.

## How identity and rights are recorded

Each accepted first page contains the normalized full title near the start.
A dated stamp must agree with the catalog ID. Only these 33 copies carry an
arXiv version in the inventory. The other 51 match at least two author
surnames or the complete name of a sole author near the title. The four
unstamped PDFs from the curated bibliography must also match 200 consecutive
normalized characters of the indexed abstract. When recorded, a DOI was
checked on the first page.

This distinction matters even for short, uncommon titles. Paul Kwiat’s
[Hyper-entangled states](https://doi.org/10.1080/09500349708231877) and
[quant-ph/9711020](https://arxiv.org/abs/quant-ph/9711020) have identical
normalized titles and different authors. The importer excludes this pairing.

The inventory’s `provenance` column distinguishes lab sites from curated public
PDFs. Its `rights` column records explicit first-page licenses where available.
The license notices are [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/)
for `1506.01649`, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
for `2111.15591` and `2505.15956`, and
[CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/) for `1803.04803`.
The labels `arxiv-copy` and `source-terms` identify copies whose specific terms
must be checked before reuse. Public access alone grants no general right to
redistribute these files. The project distributes inventory and code only.

[kwiat]: https://github.com/KwiatLab/group-website-jekyll/tree/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers
[bose]: https://github.com/Bose-Research-Group/bose-research-group.github.io/tree/3508edc00c4b48aac5d3648d8bf32681925b4e1e/content/publication
[princeton]: https://github.com/QuantumArchitecturePrinceton/QuantumArchitecturePrinceton.github.io/tree/2e0d646cb70f3807bf5236be6ae57bb84f9d5304/publications
[anantram]: https://github.com/anantrammp/anantrammp.github.io/tree/f3b75d31ce53382cf41c41667705e263874a7858/files/publications
[gates]: https://github.com/algotradingfervid/quantum-characterization-literature/tree/ca3f7a503bc3037ace156c1ab0c9c2e97b48beaf/01_gate_calibration
