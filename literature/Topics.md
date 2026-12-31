# Reading candidates by physics area

| Distinct reading candidates | With abstract | With local text | Without local text |
| ---: | ---: | ---: | ---: |
| 291,147 | 291,147 | 6,229 | 284,918 |

The [topic rules](topics.py) match words in titles and abstracts to the [physics checklist](../checklist.json). Each paper counts once per matching area. The local text column counts papers with at least one linked edition. Use the module and claim links to check the proofs. A keyword match alone says nothing about whether a paper supports a theorem.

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

The search found no matching area for 86,196 papers. The catalog lacks license information for 291,147 candidates. Check the license for the edition you plan to use.

## Gaps in local reading

This list covers subtopics where the search found papers but none had local text. A title or abstract may omit a subject that the paper discusses. The search excludes books and notes without arXiv identifiers.

No subtopics meet these conditions with the current filters.

## Reading beyond the checklist

The checklist covers only part of each topic below. A paper can appear here and in the table above.

| Topic | Articles | With local text |
| --- | ---: | ---: |
| quantum computation | 32,354 | 654 |
| many-body physics | 17,690 | 672 |
| heat engines and relaxation | 518 | 6 |
| relativistic field theory | 9,385 | 231 |
| quantum gravity | 3,819 | 86 |

The matching arXiv identifiers cover 425 months between 1991-08 and 2026-12. The last months may have incomplete counts.

See the [reference monthly counts](topics.json) and [instructions for searching and reproducing the scan](README.md#topic-inventory).
