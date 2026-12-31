# Quantum mechanics in Lean 4

This library formalizes selected results in nonrelativistic quantum mechanics.
It connects the mathematics of observables and evolution to quantitative
predictions for experiments. See [all modules](QM.lean), the
[verification checklist](checklist.json) and the [source-to-theorem
index](literature/Claims.md).

[Contribute a proof or correction](CONTRIBUTING.md) · [Report a security issue](SECURITY.md) · [Apache-2.0](LICENSE) · [Third-party notices](NOTICE)

## Choose a starting point

| Question | Where to start |
|---|---|
| Which spin results depend on a relative phase? | [Spin experiments](docs/Spin.md), [tomography](docs/Tomography.md), [geometric phase](docs/Adiabatic.md) |
| How do measurements change the state? | [Born probabilities](QM/Measurement.lean), [projective instruments](QM/Instrument.lean), [POVM dilation](docs/Dilation.md), [compatible measurements](QM/Joint.lean), [sequences](QM/Sequential/Mixed.lean) |
| What distinguishes entanglement from classical correlation? | [Bell inequalities](docs/Bell.md), [local channels](QM/Composite.lean), [entanglement](QM/Entanglement.lean) |
| Which states solve the Schrödinger equation? | [Bounded dynamics](QM/Dynamics.lean), [Stone’s theorem](QM/Stone.lean), [spectral energy statistics](QM/Energy.lean), [long-time averages](docs/Spectral.md) |
| How does an open system evolve? | [Lindblad equation, steady states and measurements](docs/Lindblad.md), [mixed states and spectral laws](docs/Ensembles.md) |
| How fast can the state change? | [Speed limits](QM/SpeedLimit.lean), [perturbation theory](docs/Perturbation.md), [product formulas and Zeno dynamics](docs/ProductFormula.md) |
| What happens to a wave packet? | [Position, momentum, the well and oscillator](docs/Wave.md), [Weyl operators](docs/Weyl.md), [coherent states](docs/Coherent.md), [barrier transmission](docs/Scattering.md), [wave operators](docs/WaveOperators.md), [Rutherford cross section](docs/Rutherford.md) |
| How are atomic and many-particle states constructed? | [Hydrogen spectrum and degeneracy](docs/Coulomb.md), [angular momentum](docs/AngularMomentum.md), [fermions](docs/Fermion.md), [bosonic Fock space](docs/Boson.md) |
| How does equilibrium constrain the work done on a quantum system? | [Thermal states, fluctuation relations and Fermi gases](docs/Thermal.md), [Planck’s oscillator and blackbody radiation](docs/Planck.md) |

[Prediction checks](tests/Predictions.lean) give small, explicit theorem
statements. For example, a particle prepared in the left half of the infinite
well has probability exactly 1/2 of being there after a quarter revival.
The [general theorem](QM/Wave/Revival.lean) retains the interference term for
an arbitrary initial state.

The [external formalizations guide](docs/FormalPapers.md) compares 132 relevant
third-party Lean packages with the topics here. Its upstream reports are
separate from the declaration counts and proof checks below.

## Build and verify

The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin
Lean, Mathlib and Physlib. With Elan and Python 3.11+ installed, run

```sh
lake exe cache get
python3 scripts/verify.py --replay
```

The first command retrieves prebuilt Mathlib artifacts. The second builds QM,
runs the Python tests and Lean examples, checks the
project declarations for transitive dependencies on unapproved axioms,
resolves the checklist and claim links, and replays the modules through
Lean’s kernel. Use `--list declarations.tsv` to export the declaration
index. After [building the literature database](literature/README.md#reproduce-the-indexed-collection),
add `--corpus` for the local edition and passage checks.

## Read a paper

From this directory, with Poppler’s `pdftotext` installed for PDFs, run

```sh
python3 -m literature lookup 1607.03236v3 --plan
python3 -m literature lookup 'https://arxiv.org/pdf/1607.03236v3#page=16' --text
```

The [reader guide](literature/Lookup.md) explains versions and fallback
sources. The [coverage report](docs/Arxiv.md) distinguishes the 3,322,331
arXiv metadata records in the pinned snapshots from the 6,229 distinct
papers with parsed texts. The 6,978 indexed editions include alternate
editions and 35 book or lecture sources, including [historical editions](docs/Historical.md),
[modern textbooks](docs/Books.md) and [course notes](docs/Notes.md).
The [classic texts index](docs/Classics.md)
adds navigation by chapter, section and topic. The [concordance](docs/Concordance.md)
connects 30 sections of Dirac, Shankar and Landau–Lifshitz to 54 Lean
theorems. Run `python3 -m literature.concordance --edition dirac4 --section 39`
to explore hydrogen offline. The distributable code includes
manifests and replay instructions. Manuscripts, local databases and build
caches stay outside version control.

## Verification checkpoint of 31 December 2026

All 599 modules built together and 117 prediction checks passed. The audit
examined 12,966 declarations, including 6,991 theorems. The only axioms
reported were `propext`, `Classical.choice` and `Quot.sound`. The 219
reviewed source entries link to 2,559 declarations. Independent kernel
replay passed for the 491-module checkpoint. All 179 Python tests passed.

The current sources include the [hydrogen spectral decomposition](docs/Coulomb.md),
[ionization and confinement](docs/Coulomb.md#what-would-a-detector-see-at-late-times),
[asymptotic completeness for Coulomb scattering](QM/WaveOperators/DollardCompleteness.lean),
[exact spin exchange in the Hubbard dimer](docs/Hubbard.md), the
[Bose–Hubbard model and exact dimer dynamics](docs/BoseHubbard.md) and
[angular redistribution in weak spherical scattering](QM/WaveOperators/AngularTransfer.lean).

A proof establishes the stated implication under its explicit hypotheses.
Those hypotheses include the physical model, the choice of measurement and
the operator domains. The library and the text collection are both incomplete.
