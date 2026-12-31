# Classical texts and the scope of the proofs

The [structural concordance](../literature/classics.json) covers the numbered
chapter files from three public, independently typeset transcriptions by
Gauss963. Each chapter was read as TeX data, checked against the pinned Git
object and identified by a SHA-256 digest. The analysis retained section
boundaries, printed-page markers and subject tags. The project contains no
book text or scans. The readings were not collated against publisher copies.

| Reading | Chapters | Section markers | Page markers | Transcription revision |
| --- | ---: | ---: | ---: | --- |
| P. A. M. Dirac, *The Principles of Quantum Mechanics*, revised fourth edition | 12 | 82 | 1–312 | `180b706406f4400255e2f7c0df1372a0a15ca45c` |
| R. Shankar, *Principles of Quantum Mechanics*, second edition | 21 | 99 | 1–653 | `b99a2ef67257057f4d185c74ea524d18caaebe92` |
| L. D. Landau and E. M. Lifshitz, *Quantum Mechanics (Non-Relativistic Theory)*, third edition | 18 | 152 | 1–650 | `fe8ab768a660a2c96674062525a0100b86424aba` |

Some chapters have no section headings. A page range records the extremes of
the markers and can include gaps. Front matter, appendices and indices lie
outside the chapter scan. The classifier uses the same [topic phrases](../literature/topics.py)
as the arXiv metadata scan. A mention of scattering inside a chapter on a
different subject can therefore count as a hit. The table below uses specific
section references selected separately.

## From the books to the mathematics

Numbers for Dirac are printed sections. For Shankar and Landau–Lifshitz,
*7.3* denotes the third section in chapter 7. The last column states the
mathematical question addressed here, including restrictions on the model.

| Subject | Places to read | Scope of the Lean statements |
| --- | --- | --- |
| Probability and measurement | Dirac §18, Shankar 4.1, Landau–Lifshitz 1.7 | [Projection](../QM/Projection.lean) assumes the Born weights and ideal selective update. The probability of an impossible branch is zero. [Lüders](../QM/Lueders.lean) characterizes when an unread finite projection measurement preserves a sharp test. |
| Ensembles | Dirac §33, Landau–Lifshitz 2.7 | [Measurement](../QM/Measurement.lean) relates vector states to trace-class density operators. [Composite](../QM/Composite.lean) treats finite-dimensional ensembles and reduced states. |
| Equations of motion | Dirac §§27–29, Landau–Lifshitz 2.3 | [Dynamics](../QM/Dynamics.lean) compares the Schrödinger and Heisenberg pictures for bounded operators. [Spectral](../QM/Spectral.lean) specifies the domain of a strong trajectory for an unbounded generator. |
| Free motion | Dirac §§30–31, Shankar 5.1 | [Kinetic energy](../QM/Wave/Kinetic.lean) and [packets](../QM/Wave/Packet.lean) use the Fourier representation on the line. A normalizable packet can have finite kinetic energy and an infinite second position moment. |
| Uncertainty | Dirac §24, Shankar 9.2–9.3, Landau–Lifshitz 2.9 | [Uncertainty](../QM/Wave/Uncertainty.lean) and [Gaussian](../QM/Wave/Gaussian.lean) distinguish the lower bound from an example attaining it. Domains matter for both operators. |
| Oscillator | Dirac §34, Shankar 7.3–7.4, Landau–Lifshitz 3.7 | [Oscillator](../QM/Wave/Oscillator.lean) treats a single spatial dimension with positive mass and frequency. |
| Hydrogen | Dirac §39, Shankar 13.1–13.2, Landau–Lifshitz 5.5 | [Ground energy](../QM/Coulomb/Ground.lean) asks for a lower bound on the entire spectrum. [Hydrogen](../QM/Coulomb/Hydrogen.lean) constructs subspaces at each Bohr energy. [Exact multiplicity](../QM/Coulomb/Multiplicity.lean) proves these are the whole eigenspaces. |
| Spin | Dirac §37, Shankar 14.3–14.4, Landau–Lifshitz 8.2–8.3 | [Rotation](../QM/Spin/Rotation.lean) and [Experiment](../QM/Experiment.lean) use a two-component spinor. Reversing the sign of the field reverses the transverse asymmetry. |
| Exchange | Shankar 10.3, Landau–Lifshitz 9.2 | [Identical particles](../QM/Identical.lean) uses a finite one-particle basis. Antisymmetry is a postulate. Exclusion and the Slater overlap formula are consequences. |
| Perturbations | Dirac §§43–44, Shankar 17.3 and 18.2, Landau–Lifshitz 6.1 and 6.3 | [Perturbation](../QM/Perturbation.lean) bounds time-evolution errors for bounded operators. For a bounded linear perturbation of a self-adjoint operator, `firstOrder_energy` derives the energy derivative from a local eigen-equation and an eigenvector branch continuous at zero with unit norm there. |
| Transmission | Dirac §49, Shankar 19.2, Landau–Lifshitz 3.9 | [Scattering](../QM/Scattering.lean) treats one-dimensional matching and flux for a rectangular potential, including the threshold case. |

## Inspect the evidence

The [two-way concordance](Concordance.md) links selected sections to named
theorems, their hypotheses and Lean's printed types. The broader structural
inventory below reports all chapter and section markers, including places
with no reviewed theorem link.

```sh
python3 -m literature.classics
python3 -m literature.classics --topic hydrogen
python3 -m literature.classics --edition dirac4 --topic 'angular momentum'
```

For a locally available copy of an analyzed TeX edition, add
`--edition dirac4 --local /path/to/chapters`. The checker reads
`chapter1.tex` through `chapter12.tex` and compares each complete record
including its digest. It never runs TeX. Edition keys for the other two
books are `shankar2` and `landau3`.

This structural inventory is separate from the [passage ledger](../literature/Claims.md)
and from the [requested reading editions](../literature/books.json).
The latter track full local copies including exact edition and usage information.
No such copies of von Neumann, Sakurai–Napolitano, Hall or Teschl were available.
The structural scan of Dirac uses the revised edition, which can differ from the
1958 fourth edition. The three books contribute no full texts to the arXiv counts.
