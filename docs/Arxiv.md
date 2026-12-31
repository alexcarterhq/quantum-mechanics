# arXiv coverage and independent checks

Of 150 selected native records from arXiv API via Sider Scholar, **150 matched** an indexed identifier and title. The selection is topical. It cannot establish the completeness of the archives.

| Observed (UTC) | Selection | Checked | Matched | With local text | Known mirror versions | Version differences |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 2026-12-29 | Initial sample | 41 | 41 | 23 | 0 | 0 |
| 2026-12-31 | Coulomb partial waves and scattering | 10 | 10 | 0 | 0 | 0 |
| 2026-12-31 | Articles cited in the theorem ledger | 52 | 52 | 52 | 0 | 0 |
| 2026-12-31 | Article IDs proposed in the citation review | 40 | 40 | 7 | 0 | 0 |
| 2026-12-31 | Lindblad dynamics and scattering theory | 7 | 7 | 6 | 0 | 0 |

Separate ID lookups for these [printed citations](Citations.md) returned “Paper not found”. They are excluded from the record totals. A successful lookup of a proposed article checks its metadata only. The context in the citing work is needed to identify a possible correction.

| Observed (UTC) | Printed ID | Proposed article checked separately |
| --- | --- | --- |
| 2026-12-31 | `0701.0401` | [0707.0401](https://arxiv.org/abs/0707.0401) |
| 2026-12-31 | `hep-ex/0109166` | [hep-ph/0109166](https://arxiv.org/abs/hep-ph/0109166) |
| 2026-12-31 | `quant-ph/0811081` | [0811.0810](https://arxiv.org/abs/0811.0810) |

Dates refer to metadata retrieval. Text availability is measured in the local replay. A native PDF link alone does not count as parsed text. Unknown mirror versions are excluded from the count of version differences.

## Local index

| Collection | Count |
| --- | ---: |
| Distinct active arXiv identifiers | 3,322,331 |
| With a quant-ph category, including cross-lists | 194,871 |
| Other categories matched by topical keywords | 83,262 |
| Additional linked records | 13,014 |
| Candidates for reading | 291,147 |
| Indexed papers with a locally parsed source | 6,229 |
| Of those papers, with a quant-ph category | 3,096 |
| Candidates without local text | 284,918 |
| Files parsed across all source editions | 8,741 |
| Passages extracted | 1,940,470 |
| Distinct arXiv citations found in those passages | 21,542 |
| Distinct IDs still unresolved as printed | 40 |

The category and keyword scan covers metadata. Source parsing records text with page, HTML fragment or line locators. Each link to a theorem requires a separate review.

See the [topic breakdown](../literature/Topics.md), [citation review](Citations.md) and [textbook concordance](Classics.md). Each article counts once in the totals, even when several editions are available.

| Metadata source | Observation dates | Files or pages | Input rows | Retained rows |
| --- | --- | ---: | ---: | ---: |
| arxivdb | 2026-12-29 to 2026-12-29 | 353 | 2,672,804 | 2,672,804 |
| geiger | 2020-01-02 to 2020-01-02 | 176 | 3,170,963 | 649,527 |

The [identifier inventory](../literature/inventory.json) covers all 237 numbered months between April 2007 and December 2026. The December snapshot is partial. All 14 interior slots absent from this snapshot returned “Paper not found” via arXiv API via Sider Scholar arxiv_work_info on 2026-12-29 ([responses](../sources/gaps.json)). Those responses do not establish why a slot is empty. The scan cannot detect an omitted tail or prove coverage of the earlier archive-specific IDs.

## Native records and mirrors

The comparison uses the identifier without its version suffix and ignores title case, Unicode composition, TeX umlauts and whitespace. Version information is shown separately. A dash denotes an unavailable field. A manuscript link refers to a specific repository revision, which can differ from the version on arXiv.

| Observed (UTC) | Live record | Title | Mirror result | Mirror version | Parsed sources |
| --- | --- | --- | --- | --- | --- |
| 2026-12-29 | [1111.3328v3](https://arxiv.org/abs/1111.3328v3) | On the reality of the quantum state | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1111.3328) |
| 2026-12-29 | [2411.14941v1](https://arxiv.org/abs/2411.14941v1) | Completeness of Energy Eigenfunctions for the Reflectionless Potential in Quantum Mechanics | match | – | – |
| 2026-12-29 | [1912.02324v3](https://arxiv.org/abs/1912.02324v3) | Non-asymptotic quantum metrology | match | – | [rubio](#source-rubio) |
| 2026-12-29 | [1704.07375v1](https://arxiv.org/abs/1704.07375v1) | Extended Nonlocal Games | match | – | [russo](#source-russo) |
| 2026-12-29 | [2510.08672v1](https://arxiv.org/abs/2510.08672v1) | A Formalization of the Generalized Quantum Stein's Lemma in Lean | match | – | – |
| 2026-12-29 | [2405.08863v1](https://arxiv.org/abs/2405.08863v1) | HepLean: Digitalising high energy physics | match | – | – |
| 2026-12-29 | [2607.05492v1](https://arxiv.org/abs/2607.05492v1) | Lean-Quantum: Toward AI-Assisted Formalization of Quantum Information | match | – | – |
| 2026-12-29 | [2012.14490v3](https://arxiv.org/abs/2012.14490v3) | Self-adjointness in Quantum Mechanics: a pedagogical path | match | – | – |
| 2026-12-29 | [1402.5537v3](https://arxiv.org/abs/1402.5537v3) | On Self-adjoint extensions and symmetries in Quantum Mechanics | match | – | – |
| 2026-12-29 | [2103.01080v3](https://arxiv.org/abs/2103.01080v3) | Observables in Quantum Mechanics and the Importance of Self-adjointness | match | – | – |
| 2026-12-29 | [quant-ph/0103153v1](https://arxiv.org/abs/quant-ph/0103153v1) | Self-adjoint extensions of operators and the teaching of quantum mechanics | match | – | – |
| 2026-12-29 | [0708.0866v3](https://arxiv.org/abs/0708.0866v3) | Singular Potentials in Quantum Mechanics and Ambiguity in the Self-Adjoint Hamiltonian | match | – | – |
| 2026-12-29 | [1905.03332v4](https://arxiv.org/abs/1905.03332v4) | The Born rule | match | – | – |
| 2026-12-29 | [1202.2728v2](https://arxiv.org/abs/1202.2728v2) | Born Rule and Noncontextual Probability | match | – | – |
| 2026-12-29 | [1912.09906v1](https://arxiv.org/abs/1912.09906v1) | Born's rule and measurement | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1912.09906) |
| 2026-12-29 | [2302.02086v1](https://arxiv.org/abs/2302.02086v1) | The Born Rule -- Axiom or Result? | match | – | – |
| 2026-12-29 | [quant-ph/0609185v3](https://arxiv.org/abs/quant-ph/0609185v3) | Heisenberg's Uncertainty Principle | match | – | – |
| 2026-12-29 | [quant-ph/0107001v2](https://arxiv.org/abs/quant-ph/0107001v2) | Position measuring interactions and the Heisenberg uncertainty principle | match | – | – |
| 2026-12-29 | [quant-ph/9501022v1](https://arxiv.org/abs/quant-ph/9501022v1) | Analysis of the Stern-Gerlach Measurement | match | – | – |
| 2026-12-29 | [1506.04632v3](https://arxiv.org/abs/1506.04632v3) | Stern-Gerlach Experiment with Higher Spins | match | – | – |
| 2026-12-29 | [quant-ph/0010079v1](https://arxiv.org/abs/quant-ph/0010079v1) | Semiclassical description of Stern-Gerlach experiments | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0010079) |
| 2026-12-29 | [1707.06794v3](https://arxiv.org/abs/1707.06794v3) | \$L^p\$-Spectrum of the Schrödinger Operator with Inverted Harmonic Oscillator Potential | match | – | – |
| 2026-12-29 | [1005.3971v1](https://arxiv.org/abs/1005.3971v1) | The su(1,1) dynamical algebra from the Schrödinger ladder operators for N-dimensional systems: hydrogen atom, Mie-type potential, harmonic oscillator and pseudo-harmonic oscillator | match | – | – |
| 2026-12-29 | [1901.04405v2](https://arxiv.org/abs/1901.04405v2) | Quadratization in discrete optimization and quantum mechanics | match | – | [dattani](#source-dattani) |
| 2026-12-29 | [2612.29586v1](https://arxiv.org/abs/2612.29586v1) | Unitary evolution, determinism and reversibility, and entropy conservation | match | – | [carcassi-stone](#source-carcassi-stone) |
| 2026-12-29 | [2003.11007v2](https://arxiv.org/abs/2003.11007v2) | The four postulates of quantum mechanics are three | match | – | [carcassi-composition](#source-carcassi-composition) |
| 2026-12-29 | [2201.11842v3](https://arxiv.org/abs/2201.11842v3) | On the reality of the quantum state once again: A no-go theorem for \$ψ\$-ontic models | match | – | [carcassi-categorization](#source-carcassi-categorization) |
| 2026-12-29 | [2206.10667v1](https://arxiv.org/abs/2206.10667v1) | On the Common Logical Structure of Classical and Quantum Mechanics | match | – | [carcassi-logic](#source-carcassi-logic) |
| 2026-12-29 | [2308.06669v3](https://arxiv.org/abs/2308.06669v3) | The unphysicality of Hilbert spaces | match | – | [carcassi-hilbert](#source-carcassi-hilbert) |
| 2026-12-29 | [2311.01951v1](https://arxiv.org/abs/2311.01951v1) | How quantum mechanics requires non-additive measures | match | – | [carcassi-qmeasure](#source-carcassi-qmeasure) |
| 2026-12-29 | [2411.00972v3](https://arxiv.org/abs/2411.00972v3) | Classical mechanics as the high-entropy limit of quantum mechanics | match | – | [carcassi-classicallimit](#source-carcassi-classicallimit) |
| 2026-12-29 | [2507.09738v1](https://arxiv.org/abs/2507.09738v1) | Response to "Are Hilbert Spaces Unphysical? Hardly, My Dear!'' | match | – | [carcassi-response](#source-carcassi-response) |
| 2026-12-29 | [2507.11735v1](https://arxiv.org/abs/2507.11735v1) | Non-additive measures for quantum probability? | match | – | [carcassi-qintegral](#source-carcassi-qintegral) |
| 2026-12-29 | [2405.10899v1](https://arxiv.org/abs/2405.10899v1) | Witnessing Entanglement and Quantum Correlations in Condensed Matter: A Review | match | – | [rendering](#archived-renderings) |
| 2026-12-29 | [2406.15615v1](https://arxiv.org/abs/2406.15615v1) | On the Multiplicity of Density Operator Representation | match | – | [rendering](#archived-renderings) |
| 2026-12-29 | [2401.07302v1](https://arxiv.org/abs/2401.07302v1) | Quantum information processing with superconducting circuits: realizing and characterizing quantum gates and algorithms in open quantum systems | match | – | [rendering](#archived-renderings) |
| 2026-12-29 | [0712.0149v1](https://arxiv.org/abs/0712.0149v1) | The Quantum Measurement Problem: State of Play | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0712.0149) |
| 2026-12-29 | [0804.4849v1](https://arxiv.org/abs/0804.4849v1) | Macroscopic observables and the Born rule | match | – | [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0804.4849) |
| 2026-12-29 | [0809.1714v3](https://arxiv.org/abs/0809.1714v3) | Heisenberg's uncertainty principle for simultaneous measurement of positive-operator-valued measures | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0809.1714) |
| 2026-12-29 | [1107.2138v4](https://arxiv.org/abs/1107.2138v4) | Understanding quantum measurement from the solution of dynamical models | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1107.2138) |
| 2026-12-29 | [1305.1280v2](https://arxiv.org/abs/1305.1280v2) | The Pilot-Wave Perspective on Spin | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1305.1280) |
| 2026-12-31 | [quant-ph/0010078v1](https://arxiv.org/abs/quant-ph/0010078v1) | On the partial wave amplitude of Coulomb scattering in three dimensions | match | – | – |
| 2026-12-31 | [quant-ph/0310019v1](https://arxiv.org/abs/quant-ph/0310019v1) | A note on Coulomb scattering amplitude | match | – | – |
| 2026-12-31 | [2207.08784v1](https://arxiv.org/abs/2207.08784v1) | Unitarizing non-relativistic Coulomb scattering | match | – | – |
| 2026-12-31 | [1112.6170v1](https://arxiv.org/abs/1112.6170v1) | Two-body Coulomb scattering and complex scaling | match | – | – |
| 2026-12-31 | [2211.02084v1](https://arxiv.org/abs/2211.02084v1) | Unitarizing infinite-range forces: Graviton-graviton scattering, the graviball, and Coulomb scattering | match | – | – |
| 2026-12-31 | [1502.03419v1](https://arxiv.org/abs/1502.03419v1) | Relativistic Coulomb scattering of spinless bosons | match | – | – |
| 2026-12-31 | [1003.0330v1](https://arxiv.org/abs/1003.0330v1) | The impact of sharp screening on the Coulomb scattering problem in three dimensions | match | – | – |
| 2026-12-31 | [1704.04305v3](https://arxiv.org/abs/1704.04305v3) | Prediction of deviations from the Rutherford formula for low-energy Coulomb scattering of wavepackets | match | – | – |
| 2026-12-31 | [2002.02047v1](https://arxiv.org/abs/2002.02047v1) | Measurability of Coulomb wavepacket scattering effects | match | – | – |
| 2026-12-31 | [2010.12459v2](https://arxiv.org/abs/2010.12459v2) | Unitarization of infinite-range forces: graviton-graviton scattering | match | – | – |
| 2026-12-31 | [2201.13310v2](https://arxiv.org/abs/2201.13310v2) | Lectures on entanglement in quantum field theory | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/2201.13310) |
| 2026-12-31 | [quant-ph/0407116v1](https://arxiv.org/abs/quant-ph/0407116v1) | Bell-Type Quantum Field Theories | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0407116) |
| 2026-12-31 | [1902.00967v2](https://arxiv.org/abs/1902.00967v2) | Lecture Notes on the Theory of Open Quantum Systems | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967) |
| 2026-12-31 | [2510.05794v1](https://arxiv.org/abs/2510.05794v1) | Implementation of multiparticle quantum speed limits on observables | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [2504.07931v2](https://arxiv.org/abs/2504.07931v2) | Quantum Speed Limit and Optimal Evolution Time in Driven-dissipative Systems | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [quant-ph/9504016v1](https://arxiv.org/abs/quant-ph/9504016v1) | The classical limit of quantum theory | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-9504016) |
| 2026-12-31 | [1607.03236v3](https://arxiv.org/abs/1607.03236v3) | Sequential measurements, disturbance and property testing | match | – | [collection](#topical-collections) |
| 2026-12-31 | [2404.11272v1](https://arxiv.org/abs/2404.11272v1) | Diagonalizing the Jaynes-Cummings Hamiltonian and Jaynes-Cummings coherent states | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [1809.07287v1](https://arxiv.org/abs/1809.07287v1) | A Physical Perspective on Control Points and Polar Forms: Bézier Curves, Angular Momentum and Harmonic Oscillators | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1809.07287) |
| 2026-12-31 | [2409.08032v2](https://arxiv.org/abs/2409.08032v2) | Near-optimal coherent state discrimination via continuously labelled non-Gaussian measurements | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [0911.2201v1](https://arxiv.org/abs/0911.2201v1) | Quantum Zeno effect and dynamics | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0911.2201) |
| 2026-12-31 | [1902.02110v6](https://arxiv.org/abs/1902.02110v6) | Classical and quantum speed limits | match | – | [publisher](#publisher-source-archives) |
| 2026-12-31 | [quant-ph/0612187v1](https://arxiv.org/abs/quant-ph/0612187v1) | Perspectives on the quantum Zeno paradox | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0612187) |
| 2026-12-31 | [1506.01649v2](https://arxiv.org/abs/1506.01649v2) | Exploring the limits of quantum nonlocality with entangled photons | match | – | [public PDF](#laboratory-and-control-papers) |
| 2026-12-31 | [0901.0534v3](https://arxiv.org/abs/0901.0534v3) | Simple pulses for elimination of leakage in weakly nonlinear qubits | match | – | [public PDF](#laboratory-and-control-papers) |
| 2026-12-31 | [quant-ph/0603175v3](https://arxiv.org/abs/quant-ph/0603175v3) | Bounds for the adiabatic approximation with applications to quantum computation | match | – | [collection](#topical-collections) |
| 2026-12-31 | [1608.08025v2](https://arxiv.org/abs/1608.08025v2) | Digital-analog quantum simulation of generalized Dicke models with superconducting circuits | match | – | [journal](#published-journal-editions) |
| 2026-12-31 | [1605.03590v2](https://arxiv.org/abs/1605.03590v2) | Elucidating Reaction Mechanisms on Quantum Computers | match | – | [collection](#topical-collections) |
| 2026-12-31 | [2109.08033v2](https://arxiv.org/abs/2109.08033v2) | Bootstrap Method in Harmonic Oscillator | match | – | [archive](#additional-archived-manuscripts) |
| 2026-12-31 | [1303.0733v1](https://arxiv.org/abs/1303.0733v1) | Cavity Optomechanics | match | – | [archive](#additional-archived-manuscripts) |
| 2026-12-31 | [2401.10077v3](https://arxiv.org/abs/2401.10077v3) | On the locality of qubit encodings of local fermionic modes | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [2506.22310v1](https://arxiv.org/abs/2506.22310v1) | Trainability of Parametrised Linear Combinations of Unitaries | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [2505.05411v1](https://arxiv.org/abs/2505.05411v1) | Quantum Simulation of Dynamical Response Functions of Equilibrium States | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [2509.25815v2](https://arxiv.org/abs/2509.25815v2) | Physically-Motivated Guiding States for Local Hamiltonians | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [hep-th/9302097v1](https://arxiv.org/abs/hep-th/9302097v1) | An Introduction into the Feynman Path Integral | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097) |
| 2026-12-31 | [1007.1493v2](https://arxiv.org/abs/1007.1493v2) | A proof of the generalized second law for rapidly-evolving Rindler horizons | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1007.1493v2) |
| 2026-12-31 | [1609.01287v2](https://arxiv.org/abs/1609.01287v2) | Holographic Entanglement Entropy | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1609.01287) |
| 2026-12-31 | [2402.10730v1](https://arxiv.org/abs/2402.10730v1) | Quantum switch as a thermodynamic resource in the context of passive states | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [2510.08265v1](https://arxiv.org/abs/2510.08265v1) | Work distribution of quantum fields in static curved spacetimes | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [2409.04550v4](https://arxiv.org/abs/2409.04550v4) | Solving Free Fermion Problems on a Quantum Computer | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [1511.07548v1](https://arxiv.org/abs/1511.07548v1) | An Invitation to Quantum Incompatibility | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1511.07548) |
| 2026-12-31 | [2509.11785v2](https://arxiv.org/abs/2509.11785v2) | Understanding Quantum Instruments Through the Analysis of \$C^\*\$-Convexity and Their Marginals | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [quant-ph/9906023v3](https://arxiv.org/abs/quant-ph/9906023v3) | Classical interventions in quantum systems. I. The measuring process | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-9906023) |
| 2026-12-31 | [1412.2409v3](https://arxiv.org/abs/1412.2409v3) | Von Neumann Was Not a Quantum Bayesian | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1412.2409) |
| 2026-12-31 | [2604.01026v1](https://arxiv.org/abs/2604.01026v1) | Error bounds for splitting methods in unitary problems | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2512.04066v2](https://arxiv.org/abs/2512.04066v2) | Instantaneous Sobolev Regularization for Dissipative Bosonic Dynamics | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2609.07464v1](https://arxiv.org/abs/2609.07464v1) | \$L^p\$ bounds for wave operators with critical electromagnetic potentials | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [1910.13487v3](https://arxiv.org/abs/1910.13487v3) | Explicit Diagonalization of Pair Interaction Models | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1910.13487) |
| 2026-12-31 | [2406.02256v2](https://arxiv.org/abs/2406.02256v2) | Integrated density of states for the Poisson point interactions on \$\\mathbf{R}^3\$ | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2604.16118v1](https://arxiv.org/abs/2604.16118v1) | Low-rank eigenvalue solvers for block-sparse matrix product states | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2402.11014v2](https://arxiv.org/abs/2402.11014v2) | Neural-network quantum states for many-body physics | match | – | [many-body](#many-body-articles) |
| 2026-12-31 | [quant-ph/0305007v2](https://arxiv.org/abs/quant-ph/0305007v2) | Quantum Physics of Simple Optical Instruments | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0305007) |
| 2026-12-31 | [1605.08506v3](https://arxiv.org/abs/1605.08506v3) | Generalized concurrence in boson sampling | match | – | [journal](#published-journal-editions) |
| 2026-12-31 | [2412.18664v2](https://arxiv.org/abs/2412.18664v2) | Laplace expansions and tree decompositions: A faster polytime algorithm for shallow nearest-neighbour Boson Sampling | match | – | [rendering](#archived-renderings) |
| 2026-12-31 | [1605.04316v2](https://arxiv.org/abs/1605.04316v2) | Locating the quantum critical point of the Bose-Hubbard model through singularities of simple observables | match | – | [journal](#published-journal-editions) |
| 2026-12-31 | [2005.00314v3](https://arxiv.org/abs/2005.00314v3) | Thermal bosons in 3d optical lattices via tensor networks | match | – | [journal](#published-journal-editions) |
| 2026-12-31 | [2406.07305v1](https://arxiv.org/abs/2406.07305v1) | No-broadcasting characterizes operational contextuality | match | – | [research](#research-datasets) |
| 2026-12-31 | [2109.00548v2](https://arxiv.org/abs/2109.00548v2) | Quantum Many-Body Scars and Hilbert Space Fragmentation: A Review of Exact Results | match | – | [archive](#additional-archived-manuscripts) |
| 2026-12-31 | [2307.16327v1](https://arxiv.org/abs/2307.16327v1) | Properties of Sequential Products | match | – | [July 2023](#july-2023-manuscript-sources) |
| 2026-12-31 | [0807.4878v1](https://arxiv.org/abs/0807.4878v1) | Introduction to Hubbard Model and Exact Diagonalization | match | – | [many-body](#many-body-articles) |
| 2026-12-31 | [2307.15177v2](https://arxiv.org/abs/2307.15177v2) | Assessing quantum dot SWAP gate fidelity using tensor network methods | match | – | [July 2023](#july-2023-manuscript-sources) |
| 2026-12-31 | [2111.15591v1](https://arxiv.org/abs/2111.15591v1) | The Deep Space Quantum Link: Prospective Fundamental Physics Experiments using Long-Baseline Quantum Optics | match | – | [public PDF](#laboratory-and-control-papers) |
| 2026-12-31 | [0707.0401v3](https://arxiv.org/abs/0707.0401v3) | J.S. Bell's Concept of Local Causality | match | – | – |
| 2026-12-31 | [1810.09934v3](https://arxiv.org/abs/1810.09934v3) | Inflationary Cosmology: From Theory to Observations | match | – | – |
| 2026-12-31 | [2405.12288v2](https://arxiv.org/abs/2405.12288v2) | Dynamical suppression of many-body non-Hermitian skin effect in Anyonic systems | match | – | – |
| 2026-12-31 | [hep-ph/0109166v1](https://arxiv.org/abs/hep-ph/0109166v1) | Particle Physics Experiments at JLC | match | – | – |
| 2026-12-31 | [quant-ph/0006043v2](https://arxiv.org/abs/quant-ph/0006043v2) | Hidden-variable theorems for real experiments | match | – | – |
| 2026-12-31 | [0811.0810v2](https://arxiv.org/abs/0811.0810v2) | De Broglie-Bohm Pilot-Wave Theory: Many Worlds in Denial? | match | – | [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0811.0810) |
| 2026-12-31 | [1503.06237v2](https://arxiv.org/abs/1503.06237v2) | Holographic quantum error-correcting codes: Toy models for the bulk/boundary correspondence | match | – | – |
| 2026-12-31 | [1503.08825v1](https://arxiv.org/abs/1503.08825v1) | Comments on the Necessity and Implications of State-Dependence in the Black Hole Interior | match | – | – |
| 2026-12-31 | [1504.05537v2](https://arxiv.org/abs/1504.05537v2) | Longitudinal nonlocality in the string S-matrix | match | – | – |
| 2026-12-31 | [1504.05536v1](https://arxiv.org/abs/1504.05536v1) | String-theoretic breakdown of effective field theory near black hole horizons | match | – | – |
| 2026-12-31 | [1505.05515v1](https://arxiv.org/abs/1505.05515v1) | Integral Geometry and Holography | match | – | – |
| 2026-12-31 | [1505.07839v1](https://arxiv.org/abs/1505.07839v1) | The Holographic Entropy Cone | match | – | – |
| 2026-12-31 | [1506.01337v2](https://arxiv.org/abs/1506.01337v2) | Violations of the Born rule in cool state-dependent horizons | match | – | – |
| 2026-12-31 | [1506.06195v1](https://arxiv.org/abs/1506.06195v1) | Mutual information and the F-theorem | match | – | – |
| 2026-12-31 | [1508.00897v2](https://arxiv.org/abs/1508.00897v2) | Canonical Energy is Quantum Fisher Information | match | – | – |
| 2026-12-31 | [1511.05179v2](https://arxiv.org/abs/1511.05179v2) | Shape Dependence of Entanglement Entropy in Conformal Field Theories | match | – | – |
| 2026-12-31 | [1601.01694v3](https://arxiv.org/abs/1601.01694v3) | Holographic duality from random tensor networks | match | – | – |
| 2026-12-31 | [1601.05416v3](https://arxiv.org/abs/1601.05416v3) | Reconstruction of Bulk Operators within the Entanglement Wedge in Gauge-Gravity Duality | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1601.05416) |
| 2026-12-31 | [1604.03110v2](https://arxiv.org/abs/1604.03110v2) | A Stereoscopic Look into the Bulk | match | – | – |
| 2026-12-31 | [1605.01075v1](https://arxiv.org/abs/1605.01075v1) | Gravitational Positive Energy Theorems from Information Inequalities | match | – | – |
| 2026-12-31 | [1605.09396v2](https://arxiv.org/abs/1605.09396v2) | Entanglement Entropy and Duality | match | – | – |
| 2026-12-31 | [1606.03307v2](https://arxiv.org/abs/1606.03307v2) | Entanglement, Holography and Causal Diamonds | match | – | – |
| 2026-12-31 | [1607.00390v2](https://arxiv.org/abs/1607.00390v2) | The g-theorem and quantum information theory | match | – | – |
| 2026-12-31 | [1607.03901v2](https://arxiv.org/abs/1607.03901v2) | The Ryu-Takayanagi Formula from Quantum Error Correction | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1607.03901) |
| 2026-12-31 | [1607.07506v1](https://arxiv.org/abs/1607.07506v1) | Deriving covariant holographic entanglement | match | – | – |
| 2026-12-31 | [1608.02040v2](https://arxiv.org/abs/1608.02040v2) | A Toy Model of Entwinement | match | – | – |
| 2026-12-31 | [1608.05101v3](https://arxiv.org/abs/1608.05101v3) | On entanglement spreading in chaotic systems | match | – | – |
| 2026-12-31 | [1706.00023v3](https://arxiv.org/abs/1706.00023v3) | Low Depth Quantum Simulation of Electronic Structure | match | – | – |
| 2026-12-31 | [quant-ph/0011046v2](https://arxiv.org/abs/quant-ph/0011046v2) | Quantum Algorithmic Entropy | match | – | – |
| 2026-12-31 | [quant-ph/0507223v1](https://arxiv.org/abs/quant-ph/0507223v1) | Generalized concurrence and limits of separability for two qutrits | match | – | – |
| 2026-12-31 | [quant-ph/0001106v1](https://arxiv.org/abs/quant-ph/0001106v1) | Quantum Computation by Adiabatic Evolution | match | – | [collection](#topical-collections) |
| 2026-12-31 | [cond-mat/0211635v1](https://arxiv.org/abs/cond-mat/0211635v1) | Conductance of a hydrogen molecule | match | – | – |
| 2026-12-31 | [2307.11071v2](https://arxiv.org/abs/2307.11071v2) | KAM, Lyapunov exponents, and the Spectral Dichotomy for typical one-frequency Schrodinger operators | match | – | – |
| 2026-12-31 | [0804.2509v1](https://arxiv.org/abs/0804.2509v1) | Infinite size density matrix renormalization group, revisited | match | – | – |
| 2026-12-31 | [1601.02165v1](https://arxiv.org/abs/1601.02165v1) | Z\$\_{2}\$ spin liquid phase on the kagome lattice: a new saddle point | match | – | – |
| 2026-12-31 | [2106.12627v4](https://arxiv.org/abs/2106.12627v4) | Provably efficient machine learning for quantum many-body problems | match | – | [archive](#additional-archived-manuscripts) |
| 2026-12-31 | [1902.04057v3](https://arxiv.org/abs/1902.04057v3) | Deep autoregressive models for the efficient variational simulation of many-body quantum systems | match | – | [many-body](#many-body-articles) |
| 2026-12-31 | [2604.24337v3](https://arxiv.org/abs/2604.24337v3) | New non-Euclidean neural quantum states from hyperbolic Lorentz recurrent architectures | match | – | [many-body](#many-body-articles) |
| 2026-12-31 | [quant-ph/0607151v1](https://arxiv.org/abs/quant-ph/0607151v1) | The sum-over-histories formulation of quantum computing | match | – | – |
| 2026-12-31 | [cond-mat/0201100v1](https://arxiv.org/abs/cond-mat/0201100v1) | Ultracold dipolar gases - a challenge for experiments and theory | match | – | – |
| 2026-12-31 | [1204.2016v1](https://arxiv.org/abs/1204.2016v1) | Simple Derivation of the Lindblad Equation | match | – | [PDF](#independent-pdf-editions), [TeX](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1204.2016) |
| 2026-12-31 | [1612.09512v3](https://arxiv.org/abs/1612.09512v3) | Efficient Quantum Algorithms for Simulating Lindblad Evolution | match | – | [collection](#topical-collections) |
| 2026-12-31 | [2408.13601v1](https://arxiv.org/abs/2408.13601v1) | Full- and low-rank exponential Euler integrators for the Lindblad equation | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2501.09607v6](https://arxiv.org/abs/2501.09607v6) | A posteriori error estimates for the Lindblad master equation | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2606.28054v3](https://arxiv.org/abs/2606.28054v3) | Static features from mixing in short- and long-range Lindbladians: Markov property and correlations | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2504.04883v2](https://arxiv.org/abs/2504.04883v2) | How Far do Lindbladians Go? | match | – | [author TeX](#author-tex-from-the-proof-archive) |
| 2026-12-31 | [2205.13204v1](https://arxiv.org/abs/2205.13204v1) | Scattering Theory in Quantum Mechanical Problems | match | – | – |

## Archived renderings

The [research collection](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/tree/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers) contributed 459 distinct articles, 413 HTML renderings and 74 PDFs. An article can occur in both formats, sometimes in different versions. The [inventory](../sources/articles.tsv) records each file digest, the version where known and the evidence used for its identity.

Across the pinned inventory, 413 article headers and 60 PDF stamps identify their records. 13 PDFs match the title on page one and 1 matches a title on a later page. The parser skipped 1 abstract page, 1 proceedings index, 3 failed HTML conversions and 1 PDF without a confirmed identity.

Parsed text can retain typesetting errors, incomplete equations and extraction artifacts. The article count records successful extraction. It does not imply a review of every claim, a complete transcription or permission to redistribute the text.

## Reformatted TeX

The [TeX collection](https://github.com/psu13/arxiv-psu/tree/639173e5b21dcfd287bc2190ff1ffa38a3dcd575) contributed 749 folders covering 732 distinct papers. Each identifier resolves in the index. In 32 folders at least 200 consecutive normalized characters of the indexed abstract matched a manuscript opening. The other included folders have a title match. Versions and filenames may differ from those on arXiv. Matching evidence cannot establish that the source contains every section.

The [inventory](../sources/tex.jsonl) lists 11 folders without either match and records 53 file-specific encoding choices among the matched folders. Those decodings are inferences. Check the original bytes for ambiguous characters. Each digest covers the raw TeX and bibliography files before decoding.

## Independent PDF editions

Of 705 candidate PDFs in the same collection, 586 have a matching dated arXiv version stamp, 7 have an explicit legacy identifier, 109 match the normalized title on the first page, 2 match at least 200 normalized characters of the abstract and 1 match a shortened lecture title and its sole author. The [PDF inventory](../sources/pdf.tsv) retains all filenames. 2 byte-identical copies were counted once and 0 files lacked sufficient evidence.

The catalog holds 703 of these PDF editions, including 8 identifiers absent from the accepted TeX set. A PDF's first page supports only that file's identity. An arXiv stamp can refer to an earlier version with another title. PDF extraction uses Poppler and preserves page numbers. Check equations against the typeset edition before using them.

## Topical collections

The [collection manifests](../sources/collections.tsv) identify 116 papers from [topical reading lists](Collections.md). 112 PDFs carry dated version stamps, 2 have matching abstracts and 2 have matching titles and authors. Only a dated stamp supports a version-specific link.

## Publisher source archives

[Quantum's public test resources](Publisher.md) add 16 papers. 14 filenames specify a version. Both the compressed file and its selected TeX and bibliography members have pinned digests. A publisher filename is the basis for these version labels. The first-page stamp check applies to PDFs only.

## Laboratory and control papers

The [additional collections](Labs.md) provide 84 PDF editions. Research groups host 51 and a quantum control bibliography supplies 33. Each first page contains the indexed title. 33 carry a dated arXiv stamp, and 38 print an identified DOI. The [file inventory](../sources/labs.tsv) records which evidence is available. Only the stamped PDFs are eligible for direct arXiv PDF requests.

## Published journal editions

The [Scientific Reports inventory](../sources/journal.tsv) contributes 948 journal articles. Of these, 946 have no other local edition. Each PDF prints the expected DOI. 800 match the indexed title and at least 200 consecutive normalized characters of the abstract. 90 match the title and at least two distinct author surnames or the full name of the sole author. The remaining 58 pass the abstract test and include at least two distinct surnames and three title words in the first 800 characters. This last group includes changed titles. All bibliographic matches may need review. Page numbers refer to the published PDF. The reader excludes these editions when given a versioned arXiv ID or a direct arXiv PDF or HTML URL.

## Additional archived manuscripts

The [file inventory](../sources/archives.jsonl) covers 104 additional identifiers. It includes 12 TeX sources and 46 PDFs, of which 31 carry dated arXiv revision stamps. The 46 derived Typst transcriptions are indexed as plain text for discovery. Verify their formulas against the originals. See the [evidence and limitations](Archives.md).

## Author TeX from the proof archive

The [manifest](../sources/proofs.tsv) identifies 349 papers with concatenated TeX retained by an independent proof archive. Its provenance record and per-article attribution notice identify the source version and CC BY 4.0 terms. 337 openings match the indexed title and an author, and 12 match a long extract of the abstract. Only the manuscript is indexed. See [the checks and limits](Proofs.md).

## Many-body articles

The [manifest](../sources/manybody.tsv) links 1,813 papers from an independent many-body benchmark archive. 456 LaTeXML renderings use HTML fragments. 1,357 PDF text extractions use file lines. 303 extractions explicitly mark nonprinting glyphs. 537 editions have a version from their headers or dated extracted stamps. Verify formulas against the original article. See [the evidence and limits](ManyBody.md).

## Research datasets

The [manifest](../sources/research.tsv) identifies 107 papers from independent research archives. 22 have unversioned LaTeXML renderings and 85 have extracted text. 77 extractions retain a dated first-page version stamp. Verify formulas against the original article. See the [evidence and rights](Research.md).

## Archived preprints

The [manifest](../sources/preprints.tsv) covers 1,284 papers. The 53 PDFs have individual license records and first-page stamps. 1,231 papers have extracted text, including 1,147 with dated version evidence. Check formulas against the original articles. See [the sources and limitations](Preprints.md).

## July 2023 manuscript sources

The [manifest](../sources/july.jsonl) identifies 199 papers. The archived metadata and local mirror agree on title and author. 188 TeX openings also match the title and an author, and 11 match a long extract of the abstract. Archive directory labels do not establish arXiv revisions. See [the source checks and limits](July.md).

## Author and book editions

### Source bohr-constitution

[On the Constitution of Atoms and Molecules, Parts I–III (1913)](https://github.com/GITenberg/On-the-constitution-of-atoms-and-molecules_72787/tree/977f2b4521b60f2642874f4015bae8b7f15d50d6/72787-h)

Parsed 1 file into 369 passages. The source digest is `db90a253b1a930ec0096be1c2d189095e762c059a854c22eb3363933ed2d749b`.

### Source bohr-essays

[The Theory of Spectra and Atomic Constitution, Three Essays, translated by A. D. Udden (1922)](https://github.com/GITenberg/The-Theory-of-Spectra-and-Atomic-Constitution-Three-Essays_47464/tree/cb40a1f55fcf9118e7c0daedf88834e2e8fede5e/47464-t)

Parsed 1 file into 429 passages. The source digest is `028207f94caf6d37dcb27a1305da2f8b768a7a590d428f65ace8f93e33ea1ef6`.

### Source bohr-fields

[On the Effect of Electric and Magnetic Fields on Spectral Lines (1914)](https://github.com/GITenberg/The-effect-of-electric-and-magnetic-fields-on-spectral-lines_73082/tree/7577674eb4705c8bf67112c932db22bd52b31815/73082-h)

Parsed 1 file into 113 passages. The source digest is `39d3746778089d0500ade4da7f999891cd71261a8e0b22d868280b102e0ff314`.

### Source bohr-lines

[On the Quantum Theory of Line-Spectra, Parts I–II (1918)](https://github.com/GITenberg/On-the-Quantum-Theory-of-Line-Spectra-Part-1-and-2_47167/tree/05e7f314808e4324dc49d31ed363d9447fea6820/47167-t)

Parsed 1 file into 513 passages. The source digest is `f5ecc8f0467588c785ad68e711647246d20815e5b541550eabb40f7042971518`.

### Source bohr-postulate

[The Quantum Postulate and the Recent Development of Atomic Theory, Nature 121, 580–590 (1928)](https://github.com/GITenberg/The-quantum-postulate-and-the-recent-development-of-atomic-theory_72800/tree/dbe72c9b4711419826ded53bbc1dda97d828aef6/72800-h)

Parsed 1 file into 72 passages. The source digest is `f50749a864832ab3f4f29273fef89f1770512447f2adbeb60f9cec9403e7fa58`.

### Source bohr-radiation

[On the Quantum Theory of Radiation and the Structure of the Atom (1915)](https://github.com/GITenberg/On-the-Quantum-Theory-of-Radiation-and-the-Structure-of-the-Atom_73087/tree/18f32df0ee0a9da39e0a7bac148e97c21eac8efd/73087-h)

Parsed 1 file into 113 passages. The source digest is `d6a9f3fc2d03b4c031318857f835b3616a14b1963bbfdc0c0275d0987553e06c`.

### Source carcassi-categorization

[On the reality of the quantum state once again: A no-go theorem for \$ψ\$-ontic models](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2021-HarriganSpekkens/HarriganSpekkensTakeTwo.tex) · [arXiv 2201.11842](https://arxiv.org/abs/2201.11842)

Parsed 1 file into 91 passages. The source digest is `e1e9ce5134df0646eeff2e526fa45297ceadfeddb010b79041ec6b173427d2be`.

### Source carcassi-classicallimit

[Classical mechanics as the high-entropy limit of quantum mechanics](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2024-ClassicalLimit/classicalLimitArticle.tex) · [arXiv 2411.00972](https://arxiv.org/abs/2411.00972)

Parsed 1 file into 145 passages. The source digest is `ac7a844d070785f9ad47d506961d70a605e8329355af8b115ee8573244b5a47b`.

### Source carcassi-composition

[The four postulates of quantum mechanics are three](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2019-QuantumComposition/Source/QuantumComposition.tex) · [arXiv 2003.11007](https://arxiv.org/abs/2003.11007)

Parsed 1 file into 134 passages. The source digest is `bcc467745412e02f403d3fd932469438d40852d7e9a0c2eb45810b4cac93188a`.

### Source carcassi-hilbert

[The unphysicality of Hilbert spaces](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2023-HilbertQuantum/HilbertQuantum.tex) · [arXiv 2308.06669](https://arxiv.org/abs/2308.06669)

Parsed 1 file into 156 passages. The source digest is `4fb4b306d1fc9789a1b3c8fb8b3dab004d04e23f2e9c5587915cb794df886f14`.

### Source carcassi-logic

[On the Common Logical Structure of Classical and Quantum Mechanics](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2020-QuantumLogic/Source/quantumlogic.tex) · [arXiv 2206.10667](https://arxiv.org/abs/2206.10667)

Parsed 1 file into 113 passages. The source digest is `a488481003469dac9431d0b61231e188b699873335abc7ceb7a39377ef4b208f`.

### Source carcassi-qintegral

[Non-additive measures for quantum probability?](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Proceedings/2024-IPMU/carcassi-quantummeasure.tex) · [arXiv 2507.11735](https://arxiv.org/abs/2507.11735)

Parsed 1 file into 37 passages. The source digest is `316fd14b3e0656bd0089807677345bb90a8f664e97b3d28cfebb201e6892cab8`.

### Source carcassi-qmeasure

[How quantum mechanics requires non-additive measures](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Proceedings/2023-QIP/QuantumMeasure.tex) · [arXiv 2311.01951](https://arxiv.org/abs/2311.01951)

Parsed 1 file into 68 passages. The source digest is `7337a3a63641773410891b73e785f74410f9ca0daa0b19d4de060bb547db5f84`.

### Source carcassi-response

[Response to "Are Hilbert Spaces Unphysical? Hardly, My Dear!''](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2025-HilbertSpaceResponse/main.tex) · [arXiv 2507.09738](https://arxiv.org/abs/2507.09738)

Parsed 1 file into 23 passages. The source digest is `b89687b9bbbb3d1db2ea9e3db4818d6f73c1fcfa5f5e43b56b8d9706842edcac`.

### Source carcassi-stone

[Unitary evolution, determinism and reversibility, and entropy conservation](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2026-QuantumOntologySI/QuantumOntologySI2.tex) · [arXiv 2612.29586](https://arxiv.org/abs/2612.29586)

Parsed 1 file into 117 passages. The source digest is `3c4311fdb3596ee7437f7ffc554da0c2402ac8fa25e461f025661a7c74741267`.

### Source certik

[Theoretical Physics Reference, quantum and statistical physics with selected mathematics](https://github.com/certik/theoretical-physics/tree/58db800854ca2069794a2664aa1cebfb8b8e10db/src)

Parsed 20 files into 3,214 passages. The source digest is `c5253066f9ac023ba97daec27e925c7d22229b1a64e21ab8194fce6d79204e71`.

### Source dattani

[Quadratization in discrete optimization and quantum mechanics](https://github.com/HPQC-LABS/Book_About_Quadratization/tree/11b8863005e153c85bb6af17ab89eb197cefd2ab/Volume_1) · [arXiv 1901.04405](https://arxiv.org/abs/1901.04405)

Parsed 4 files into 1,289 passages. The source digest is `76a07399769fd9a59826cb73bb45b93d35800142ded417294369796efe9a23fb`.

### Source evangelista

[Notes on Electronic Structure Theory](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/tree/635c9df4951c89b6beb85dfaf546ffa9ad615df0)

Parsed 16 files into 1,383 passages. The source digest is `4e0a0dd37cb3a08dae7e6217310722618d25dee7b1db76ed202e811e4bf23bc7`.

### Source evangelista-chem331

[Physical Chemistry I Lecture Notes](https://github.com/fevangelista/CHEM331-PhysicalChemistryI/tree/aa4480e92e595378418669c54a79158ed6d05023)

Parsed 15 files into 650 passages. The source digest is `e8d1dfbd274e4e4a866bcadd26f96680b6748106a6531aec3247fdf95815a44e`.

### Source frangi

[Advanced Quantum Mechanics](https://github.com/bfrangi/advanced-quantum-mechanics-notes/tree/2ce8531ef3fc39071095343ada4534b435a01a72)

Parsed 9 files into 1,011 passages. The source digest is `a44486122d3926926e72e5df84c9b499fdc34b9acfc6585ad0c092b735544261`.

### Source ingold

[Introduction to Feynman path integrals](https://github.com/gertingold/feynman-intro/tree/9fbaaaa0af4de3bbec266bf298c383ad70160056)

Parsed 8 files into 278 passages. The source digest is `4357e30bbea1dd952e2b73caffea8c52d159e477b685cb42dd571a3eecf0b194`.

### Source kramers-holst

[The Atom and the Bohr Theory of Its Structure, translated by R. B. Lindsay and Rachel T. Lindsay (1923)](https://github.com/GITenberg/The-atom-and-the-Bohr-theory-of-its-structure_70708/tree/e6bb853fce92efd72e0763940d72985f8c2ed30e/70708-h)

Parsed 1 file into 688 passages. The source digest is `ece98a4c1c21cd2d9eaafb46fc490e1691b8946c7ef48a710c91d350c9b2a959`.

### Source lippitz

[Experiments in Spectroscopy](https://github.com/Lippitz-Lab/Spectroscopy/tree/ca1690f43093cf4e2ae164c73e5c99e9a1606e59)

Parsed 24 files into 1,479 passages. The source digest is `951eaed61c40b8e58e9073328a1e8e889eb7106733dac678012cb7a7ab8681d1`.

### Source madsen

[A Quantum Mechanic's Guide](https://github.com/madsenmj/book-quantum-mechanics/tree/364bd956f89122fb535582f8e4529c63ed069cec/src)

Parsed 8 files into 2,141 passages. The source digest is `e0798ee51318bbdf84f19429c57536de67d725df0ad967b3db30c3d86964c2d5`.

### Source mancino-manybody

[Quantum Many Body Theory](https://github.com/gioelemanci/Theoretical-Physics---Notes/tree/7c384446db4ef9feb48332e428be649698ff1106/Quantum%20Many%20Body%20Theory/chapters)

Parsed 12 files into 1,508 passages. The source digest is `e3b197182d360423713ad149beda7ad731f36eba6834e5bc25990c13410ad456`.

### Source mancino-path

[Relativistic Quantum Mechanics and Path Integrals](https://github.com/gioelemanci/Theoretical-Physics---Notes/tree/7c384446db4ef9feb48332e428be649698ff1106/Relativistic%20Quantum%20Mechanics%20and%20Path%20Integrals/chapters)

Parsed 14 files into 1,517 passages. The source digest is `c06a2f7e06c92d50f6e3b920801ab3ce2312a778c86199feab55d26b5956a4c0`.

### Source mqm

[Mathematical Quantum Mechanics, LMU winter 2016/17 (unofficial notes and supplements)](https://github.com/atdotde/mqmnotes/tree/25ab898ada7edbc432ef07eaabded9899a123bfb)

Parsed 3 files into 532 passages. The source digest is `3e03dfc69faa7c43c7eeefd0aa7e7d48148e8eb95f692727e561dcf15daa9ffc`.

### Source openstax-v3

[University Physics Volume 3, preface and Chapters 6–9](https://github.com/openstax/osbooks-university-physics-bundle/tree/12ebc76dc68a2026b8f6a7b876234d438568836d/modules)

Parsed 31 files into 3,119 passages. The source digest is `7b17b1b72906c43b3fef471fa2c78d8d07cae28853cf751916ab0f90b3731e0b`.

### Source osborne

[Theoretical Physics C, v0.3 (English edition)](https://github.com/tobiasosborne/theoretical-physics-C/tree/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en)

Parsed 22 files into 797 passages. The source digest is `b92f74574498bb79c5608937c0c10f6778b905a8485daf53958de1e8258c0935`.

### Source planck-lectures

[Eight Lectures on Theoretical Physics, delivered at Columbia University in 1909, translated by A. P. Wills (1915)](https://github.com/GITenberg/Eight-Lectures-on-Theoretical-PhysicsDelivered-at-Columbia-University-in-1909_39017/tree/db635f2f6f3a839d04be8b66d0d033a9142fb300/39017-t)

Parsed 1 file into 1,047 passages. The source digest is `6e9cd2bb8d5b8b4bdac9a521d1565462d1a596e4597392dd528cf362bcd0ff76`.

### Source planck-origin

[The Origin and Development of the Quantum Theory, 1920 Nobel address, translated by H. T. Clarke and L. Silberstein (1922)](https://github.com/GITenberg/The-Origin-and-Development-of-the-Quantum-Theory_33663/tree/ad0a6c5abc62f98b7015dce2dda12ae54facc896/33663-t)

Parsed 1 file into 150 passages. The source digest is `6c968931953ca002ab9340dd1b780e26e16454393b75e7c70eb94fb9d97216b9`.

### Source planck-radiation

[The Theory of Heat Radiation, second German edition, translated by Morton Masius (1914)](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/tree/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t)

Parsed 1 file into 1,855 passages. The source digest is `5694a6a9f5941476adba44429e8109a50f5b77c841a07b936203f8a7a317e446`.

### Source planck-thermo

[Vorlesungen über Thermodynamik, siebente Auflage (1922)](https://github.com/GITenberg/Vorlesungen--ber-ThermodynamikSiebente-Auflage_31564/tree/6f54eed246d571375a727994ee6997dd6c3a32d9/31564-t)

Parsed 1 file into 2,657 passages. The source digest is `37265d4712a174cf4cca4e2cf19272c9511e8474273eaba556243a37a91090c0`.

### Source rocchietti-qft

[Introduction to Quantum Field Theory](https://github.com/pirosapphic/latex_notes/tree/5b3a4313631d4217d963dd32aed03a380ee3fe99/intro_QFT)

Parsed 28 files into 892 passages. The source digest is `4f17bcc9c52e8d710c74167ca07dd77f9b0dd10e6636fe21dcf3280507295326`.

### Source rocchietti-qm

[Appunti di Meccanica Quantistica II](https://github.com/pirosapphic/latex_notes/tree/5b3a4313631d4217d963dd32aed03a380ee3fe99/LT_courses/mq2/latex_source)

Parsed 27 files into 1,083 passages. The source digest is `22ef0a625d75c8cae29982e5172e63fbc88c591df93cab1616f5ab7a2c629720`.

### Source rubio

[Non-asymptotic quantum metrology](https://github.com/rubiojimenez/nonasymptotic-quantum-metrology/tree/f1fc8318396866fdfd2a1341cbf63e82e07c9074/thesis) · [arXiv 1912.02324](https://arxiv.org/abs/1912.02324)

Parsed 14 files into 1,430 passages. The source digest is `d6744911af83c76a1398dc2010d2350baccdbcc78dc0fd08826fac3417a75856`.

### Source russo

[Extended Nonlocal Games](https://github.com/vprusso/phd_thesis/tree/d68b221c1db61ffb146c18d3027681ee0eb0fe29/thesis) · [arXiv 1704.07375](https://arxiv.org/abs/1704.07375)

Parsed 34 files into 2,688 passages. The source digest is `76ceb44cf7c2205a4e4d375745c7ad75267b647329b089b5599a22541d4c0e06`.

### Source schuller

[Lectures on Quantum Theory](https://github.com/sreahw/schuller-quantum/tree/aabdd400ec8a90d1071c04da388f1e68e5b7053e/qt)

Parsed 12 files into 475 passages. The source digest is `d04180a2eef05b83ee8f75aa6628238ae8864e114e115e12afe910fe320786a0`.

### Source seago-qft

[Quantum Field Theory](https://github.com/WilloughbySeago/Uni-Notes/tree/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-5/Quantum-Field-Theory)

Parsed 4 files into 3,136 passages. The source digest is `1a82b47b2d9a1f7880a0cb63366bfa00ec59894eea1b5afc9151ef85a6ea2434`.

### Source seago-qt

[Quantum Theory](https://github.com/WilloughbySeago/Uni-Notes/tree/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Quantum-Theory)

Parsed 5 files into 1,289 passages. The source digest is `5cfab74014342f9b25a2e9ddd2b71ef5dd1bab025f7385ae56f51d5e88b57e1b`.

### Source seago-stat

[Statistical Physics](https://github.com/WilloughbySeago/Uni-Notes/tree/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Statistical-Physics)

Parsed 1 file into 1,048 passages. The source digest is `f47be85a794e2b9572303fae3ecef45a77838708e06aaa109622e505007caa88`.

### Source seago-symmetry

[Symmetries of Quantum Mechanics](https://github.com/WilloughbySeago/Uni-Notes/tree/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Symmetries-of-Quantum-Mechanics)

Parsed 8 files into 1,683 passages. The source digest is `57cca7573bc96d0a9ad1792bf18ae5d9b5db3d54d3ce054bf8f9936a5f8d8726`.

### Source spins-first

[Quantum Mechanics: A Spins-First, Experimental Approach](https://github.com/QuadriviumPress/quantumMechanics/tree/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters)

Parsed 12 files into 2,141 passages. The source digest is `5c63dfd34a678a274cd2452ff626b04a733605108b028911b121d00532cd8932`.

### Source tbt-scattering

[散射理论讲义笔记 / Lecture Notes on Scattering Theory](https://github.com/tianbaiting/scatteringTheory/tree/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note)

Parsed 18 files into 3,677 passages. The source digest is `571113cb185f23be8f09282c0d27e41fd052212ccae256aaa9deb8318c39e657`.

### Source wang

[Quantum Mechanics I, independent notes on MIT OCW 8.04](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/tree/dd46c8262eebaa4760265df7e8a71cacba0466bd)

Parsed 16 files into 784 passages. The source digest is `9d773c12d75fd01f25793d4324b59ebcbc86e502bc2841c08a28d1b6180a21d0`.

### Source weil

[PHYS 500, Graduate Quantum Mechanics I](https://github.com/RioWeil/PHYS500-notes/tree/84c2339c8a5eb2e4948f48aeacc71f5b9246131d)

Parsed 32 files into 1,133 passages. The source digest is `733f7490afb7a51db520b26b71d473858d18e6b8aba522e0101d896576ac73c2`.

### Source zheng

[Nuclear Quantum Effects and Introduction to Imaginary Time Path Integrals Methods](https://github.com/QijingZheng/introduction_to_imaginary-time_path_integrals/tree/770096cf98b4df564c9b87b85e34c791b3f03a06/frames)

Parsed 22 files into 218 passages. The source digest is `3d194742e9769431415c5e50ce3a18dc0668cd234e3473a80c98bf6dc33a862c`.

## Reproduction

See [the acquisition and integrity checks](../literature/README.md) and [the passage-to-theorem map](../literature/Claims.md). Run `python3 -m sources --fetch` to obtain the [pinned reading editions](../sources/reading.json) and `python3 -m sources.rendered --fetch` for the article renderings. Run `python3 -m sources.reformatted --fetch` for the TeX collection and `python3 -m sources.stamped --fetch` for the independently verified PDFs. Use `python3 -m sources.collections --fetch` for the topical reading lists and `python3 -m sources.journal --fetch` for the journal editions. Run `python3 -m sources.publisher --fetch` for Quantum’s TeX sources, `python3 -m sources.labs --fetch` for laboratory and quantum control PDFs, `python3 -m sources.archives --fetch` for the other archived sources, `python3 -m sources.proofs --fetch` for the concatenated TeX, `python3 -m sources.manybody --fetch` for the many-body papers, `python3 -m sources.research --fetch` for the other research datasets, `python3 -m sources.preprints --fetch` for the archived preprints, `python3 -m sources.july --fetch` for July 2023 TeX sources and `python3 -m sources.verify --markdown docs/Arxiv.md` to compare the resulting index with [the native sample](../sources/arxiv.json).
