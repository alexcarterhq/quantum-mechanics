# Reading candidates by physics area

| Distinct reading candidates | With abstract | With local text | Without local text |
| ---: | ---: | ---: | ---: |
| 291,147 | 291,147 | 6,229 | 284,918 |

The [topic rules](topics.py) search titles and abstracts for phrases associated with the [physics requirements](../checklist.json). Each row counts distinct IDs. Areas can overlap. A paper counts as parsed if any local edition is linked to its arXiv ID. The links lead to representative Lean modules and reviewed claims. A phrase match does not establish that a specific paper supports a theorem.

| Area and Lean module | Articles | With local text | Without local text | Reviewed examples |
| --- | ---: | ---: | ---: | --- |
| [`spin`](../QM/Spin.lean) · precession, spin measurements, two levels | 16,517 | 364 | 16,153 | [Claims](Claims.md#spin) |
| [`states`](../QM/Measurement.lean) · pure and mixed states, statistics, PVM and POVM | 48,477 | 1,114 | 47,363 | [Claims](Claims.md#measurement) |
| [`composite`](../QM/Composite.lean) · tensors and subsystems, entanglement and Bell, identical particles | 70,532 | 1,513 | 69,019 | [Claims](Claims.md#composite) |
| [`dynamics`](../QM/Stone.lean) · operators and spectra, Stone and unitary groups, evolution | 44,581 | 616 | 43,965 | [Claims](Claims.md#spectral) |
| [`waves`](../QM/Wave.lean) · position and momentum, Fourier, commutation and uncertainty | 40,742 | 869 | 39,873 | [Claims](Claims.md#wave) |
| [`models`](../QM/Wave/Oscillator.lean) · free particle, square well, oscillator, barrier, hydrogen | 13,691 | 220 | 13,471 | [Claims](Claims.md#wave) |
| [`extensions`](../QM/AngularMomentum.lean) · angular momentum, symmetries, perturbation, scattering, open systems | 75,526 | 1,698 | 73,828 | [Claims](Claims.md#spin) |
| [`thermal`](../QM/Thermal.lean) · equilibrium, work and fluctuations, free fermions | 8,616 | 174 | 8,442 | [Claims](Claims.md#thermal) |

Articles without an area match total **86,196**. The metadata lacks an article license for **291,147** candidates. Check the actual edition before using a source.

## Gaps in local reading

These subtopics have matching metadata but no matching paper with local text. A local text may discuss a subject absent from its title and abstract. This comparison excludes books and notes without arXiv IDs.

No subtopics meet this criterion for the current filters.

## Reading beyond the checklist

The following phrases suggest additional topics. They can occur in papers that also match a checklist area. The checklist does not cover these subjects in full.

| Topic | Articles | With local text |
| --- | ---: | ---: |
| quantum computation | 32,354 | 654 |
| many-body physics | 17,690 | 672 |
| heat engines and relaxation | 518 | 6 |
| relativistic field theory | 9,385 | 231 |
| quantum gravity | 3,819 | 86 |

The matched identifiers span 425 represented months from 1991-08 to 2026-12. Each month comes from the identifier. Counts can be incomplete near the archive cutoff.

See the [reference monthly counts](topics.json) and [instructions for searching and reproducing the scan](README.md#topic-inventory).
