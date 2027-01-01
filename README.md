# Quantum mechanics in Lean 4

## Contribute with a coding agent

Check a physics prediction, verify a textbook reference or improve a Python tool.
**Paste this prompt into a coding agent with GitHub access.**

```text
Work on https://github.com/alexcarterhq/quantum-mechanics from the latest main.
Read AGENTS.md. If it's missing, use the guide linked in pinned issue #17.

Pick the highest-priority unclaimed issue labeled agent-ready that you can
verify within my budget. If unsure, choose a small one. You may post /claim
and /release on that issue only. Confirm the reservation before starting.

Make one focused change and run the checks. Show me the diff, results,
skipped checks and proposed PR title and body. Ask for my approval and wait
before creating a fork, pushing or opening a PR against main. If I prefer
to submit manually or you can't publish, give me a self-contained .patch
file and its base commit. If blocked, save your progress and release the claim.
```

Reservations are public and last up to 24 hours. Review the changes before
you approve a pull request.

[Browse open tasks](https://github.com/alexcarterhq/quantum-mechanics/issues?q=is%3Aissue%20is%3Aopen%20label%3Aagent-ready) · [How reservations work](AGENTS.md) · [Contribute without an agent](CONTRIBUTING.md)

## About the library

This library formalizes selected results in nonrelativistic quantum mechanics.
The Lean proofs specify the model, measurement and operator domains behind
each prediction.

Prepare a particle in the left half of an infinite square well. After a
quarter of the revival time, the probability of finding it there is
[exactly 1/2](tests/Predictions.lean#L140-L144). The [proof](QM/Wave/Revival.lean#L412-L445)
shows why the interference term vanishes. The initial wavefunction and its
reflection occupy opposite halves of the well.

[Browse the modules](QM.lean) · [Check the proof requirements](checklist.json) · [Find a theorem by source](literature/Claims.md)

## Explore the physics

| Question | Guides and proofs |
| --- | --- |
| How does a relative phase affect a spin measurement? | [Spin experiments](docs/Spin.md), [tomography](docs/Tomography.md), [geometric phase](docs/Adiabatic.md) |
| How does a measurement change the state? | [Born probabilities](QM/Measurement.lean), [projective instruments](QM/Instrument.lean), [measurement dilation](docs/Dilation.md), [compatible measurements](QM/Joint.lean), [sequential measurements](QM/Sequential/Mixed.lean) |
| Which correlations rule out a local model? | [Bell inequalities](docs/Bell.md), [local channels](QM/Composite.lean), [entanglement](QM/Entanglement.lean) |
| Which states solve the Schrödinger equation? | [Bounded dynamics](QM/Dynamics.lean), [Stone's theorem](QM/Stone.lean), [energy measurements](QM/Energy.lean), [long-time averages](docs/Spectral.md) |
| How does an open system evolve? | [Lindblad equation and steady states](docs/Lindblad.md), [mixed states and spectral laws](docs/Ensembles.md) |
| How fast can a state change? | [Speed limits](QM/SpeedLimit.lean), [perturbation theory](docs/Perturbation.md), [product formulas and Zeno dynamics](docs/ProductFormula.md) |
| How does a wave packet move? | [Free motion, the well and the oscillator](docs/Wave.md), [Weyl operators](docs/Weyl.md), [coherent states](docs/Coherent.md) |
| What does a scattering experiment measure? | [Barrier transmission](docs/Scattering.md), [wave operators](docs/WaveOperators.md), [Rutherford cross section](docs/Rutherford.md), [angular redistribution in weak spherical scattering](QM/WaveOperators/AngularTransfer.lean) |
| Which states of hydrogen stay bound? | [Spectrum and degeneracy](docs/Coulomb.md), [ionization and confinement](docs/Coulomb.md#what-would-a-detector-see-at-late-times), [asymptotic completeness for Coulomb scattering](QM/WaveOperators/DollardCompleteness.lean) |
| How do you construct a many-particle state? | [Angular momentum](docs/AngularMomentum.md), [fermions](docs/Fermion.md), [bosonic Fock space](docs/Boson.md) |
| How do particles move between two sites? | [Spin exchange in the Hubbard dimer](docs/Hubbard.md), [Bose–Hubbard dimer dynamics](docs/BoseHubbard.md) |
| What can you predict at thermal equilibrium? | [Thermal states, work and Fermi gases](docs/Thermal.md), [Planck's oscillator and blackbody radiation](docs/Planck.md) |

## Build and verify

Install Elan, Git, Poppler and Python 3.11 or later. The [toolchain](lean-toolchain)
and [Lake manifest](lake-manifest.json) specify the versions of Lean, Mathlib
and Physlib. Run these commands in the repository root.

```sh
lake exe cache get
python3 scripts/verify.py --replay
```

Lake downloads prebuilt Mathlib files. The [verification script](scripts/verify.py)
runs the Python tests, builds the library and checks the Lean examples
and theorem references. It checks every project declaration for direct
and indirect dependencies on unapproved axioms.

* `--replay` runs an independent kernel check of the compiled proofs.
* `--list declarations.tsv` exports each declaration's kind, module and name.
* `--corpus` checks local editions and cited passages. [Build the database](literature/README.md#reproduce-the-indexed-collection) first.

## Look up a paper or textbook

You can read one paper without building the database. Use `--plan` to list
available files without downloading them. The second command uses Poppler's
`pdftotext` to read Lemma 15 on page 16.

```sh
python3 -m literature lookup 1607.03236v3 --plan
python3 -m literature lookup 'https://arxiv.org/pdf/1607.03236v3#page=16' --text
```

The [reader guide](literature/Lookup.md) explains how to select a version.
The [catalog](docs/Arxiv.md) has metadata for 3,322,331 arXiv papers and
text for 6,229. Its 6,978 editions include alternate versions and 35 book
or lecture sources. See [historical editions](docs/Historical.md),
[modern textbooks](docs/Books.md) and [lecture notes](docs/Notes.md).
The repository includes [import instructions](literature/README.md).
Manuscripts, databases and caches stay local.

[Browse textbook sections](docs/Classics.md) or use the [concordance](docs/Concordance.md)
to find 54 Lean theorems linked to 30 sections in three books. This offline
example looks up hydrogen in Dirac's textbook.

```sh
python3 -m literature.concordance --edition dirac4 --section 39
```

## Verification results for 31 December 2026

All 573 modules built together. All 115 [prediction checks](tests/Predictions.lean)
and 179 Python tests passed. The last independent kernel replay passed
at an earlier checkpoint of 491 modules.

The [audit](tests/Audit.lean) found only `propext`, `Classical.choice` and
`Quot.sound` across 12,513 declarations, including 6,764 theorems.
The [source index](literature/Claims.md) links 215 reviewed entries to
2,366 declarations. These counts exclude the [132 external Lean packages](docs/FormalPapers.md).

## Contribute

[Propose a proof or correction](CONTRIBUTING.md) · [Report a security issue](SECURITY.md) · [Apache-2.0 license](LICENSE) · [Third-party notices](NOTICE)
