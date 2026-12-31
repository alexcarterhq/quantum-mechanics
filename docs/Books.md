# Two open physics textbooks

The [reading list](../sources/reading.json) covers 51 files and 6,333 passages
in two textbooks. The index preserves equations and the location of the
surrounding text. The tables below link each passage to a Lean declaration.
Compare the hypotheses in Lean with the assumptions in the book. Lean checks
the formal proof only.

## Find an equation

From the repository root, fetch either key or both. The first command checks each pinned revision and aggregate SHA-256 before installing its passages in the local catalog. The reader works offline after that.

```sh
python3 -m sources --fetch --only openstax-v3 certik
python3 -m sources.notes openstax-v3 --path m58576/index.cnxml --lines L30
python3 -m sources.notes openstax-v3 --path m58576/index.cnxml --contains '[fs-id1170904030971]'
python3 -m sources.notes certik --path math/operators.rst --headings
python3 -m sources.notes certik --path quantum/fermi.rst --lines L10-L16
```

The first OpenStax lookup returns the position probability equation with its original MathML. The second also finds any references to that ID in the module. IDs can repeat in different modules, so keep the path with the ID. Line filters return whole intersecting passages, including equations that begin before the requested line.

## OpenStax, University Physics Volume 3

The [preface](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m62204/index.cnxml#L148-L151) credits Samuel J. Ling, Jeff Sanny and William Moebs as senior contributing authors. The selection includes that preface and the 30 modules of [chapters 6–9](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/collections/university-physics-volume-3.collection.xml#L85-L134) on photons and matter waves, quantum mechanics, atomic structure and condensed matter. For this revision the [publisher notice](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/README.md#L12-L14) and [license](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/LICENSE) specify **CC BY-NC-SA 4.0**. Observe the attribution, noncommercial and share-alike conditions and any separate credits for third-party material.

The [CNXML reader](../literature/cnxml.py) produced 3,119 passages. All 2,460 MathML elements, including two empty ones, survive as source markup. Every one of the 4,576 ID attributes has a matching bracketed label in its module. Ordinary prose is extracted from the XML. Structural labels, equation IDs, cross-references, exercise and solution locations, captions and available image descriptions stay searchable. Multiple blocks on the same physical source span share one locator. The reader rejects DTDs and processing instructions and never follows links or loads media.

| Pinned source | Formal comparison |
| --- | --- |
| [Position density](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58576/index.cnxml#L29-L31), `fs-id1170904030971` | [`QM.Wave.position_measure`](../QM/Wave/SpectralBridge.lean) identifies the position spectral measure with the Born measure on the whole Hilbert space. A unit vector gives total probability one. |
| [Position and momentum](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58578/index.cnxml#L25-L29), `fs-id1170901907603` | [`QM.Wave.FreeParticle.heisenberg_full`](../QM/Wave/WeakCCR.lean) proves Δx Δp ≥ ℏ/2 for unit vectors in the intersection of both operator domains. Neither product domain is required. |
| [Dirichlet box](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58580/index.cnxml#L45-L60), `fs-id1170901570846` | [`QM.Wave.Well.energy_formula` and `complete`](../QM/Wave/Well.lean) give the energies and completeness of the sine modes. The textbook's first mode corresponds to Lean index 0. |
| [Oscillator](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58581/index.cnxml#L45-L55), `fs-id1170902648181` | [`QM.Wave.Oscillator.ground_energy`, `zero_point_bound` and `eigenvalue_iff`](../QM/Wave/Oscillator.lean) describe the levels and lower bound. Line 45 asks for symmetric wave functions, which would wrongly exclude the odd modes exhibited at lines 54–55. |
| [Rectangular barrier](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58582/index.cnxml#L97-L107), `fs-id1170901632138` | For 0 < E < V₀, [`QM.Scattering.Problem.transmission_below`](../QM/Scattering/Transmission.lean) gives the exact coefficient. [`thick_asymptotic`](../QM/Scattering/Width.lean) gives the precise limit of exp(2κL) T as L → ∞, namely 16(E/V₀)(1 − E/V₀). |
| [Hydrogen](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58584/index.cnxml#L82-L93), `fs-id1170902869741` | For an attractive Coulomb potential, [`QM.Coulomb.rydberg_spectrum`](../QM/Coulomb/Spectrum.lean) and [`multiplicity`](../QM/Coulomb/Multiplicity.lean) give −Ry/(n + 1)² with orbital multiplicity (n + 1)², excluding spin. Use Ry > 0. The double negative in lines 82–83 conflicts with the negative energy at line 91. The nine-dimensional example has Lean index 2. |

## Ondřej Čertík, Theoretical Physics Reference

The [contributors](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/contributors.rst#L5-L12) are Ondřej Čertík, Karel Výborný, Jean Jordaan, Lei Ma and N. Sukumar. The [project notice](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/README.rst#L4-L11) applies the [MIT license](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/LICENSE#L1-L17) to the book. Retain the copyright and permission notice in copies or substantial excerpts.

The selection includes the three introductory and contributor files, all ten quantum sections, three statistical mechanics files, and the mathematical sections on operators, transforms, spherical harmonics and the Wigner D function. The [reStructuredText reader](../literature/rst.py) produced 3,214 passages, including 1,451 displayed math directives. It preserves the original TeX within equations. It never builds Sphinx, runs code or resolves directives such as this [literal include](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/math/operators.rst#L1618-L1620).

| Pinned source | Formal comparison |
| --- | --- |
| [Fourier normalization](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/math/transforms.rst#L1-L13) | [`QM.Wave.fourier_integral_ae`](../QM/Wave/Plancherel.lean) identifies the L² transform with its integral almost everywhere on L¹ ∩ L². Convert the book's angular frequency ω to 2πξ for the Lean Fourier convention. |
| [Momentum boundary term](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/math/operators.rst#L146-L181) | A vanishing boundary form shows symmetry on a chosen domain. Self-adjointness also requires equality with the adjoint domain. [`QM.Wave.FreeParticle.momentum_graph_iff_regular`](../QM/Wave/MomentumRegularity.lean) characterizes the whole-line momentum graph using a locally absolutely continuous representative and its derivative in L². |
| [First Born approximation](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/qm.rst#L1194-L1203) | The book writes a plane-wave Fourier transform at momentum transfer k′ − k. [`QM.WaveOperators.Localizer.firstBorn_inner`](../QM/WaveOperators/Optical.lean) treats a wave-packet matrix element under explicit product and probe hypotheses. It does not justify the plane-wave limit. |
| [Boson commutators](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/qft.rst#L1771-L1775) and [fermion anticommutators](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/qft.rst#L1796-L1800) | For finitely many modes, [`QM.Boson.ccr` and `ccr_closed`](../QM/Boson/CCR.lean) prove the mixed commutator on a common core and on the domain of the commutator of the closed operators. [`QM.Fermion.car_mixed`](../QM/Fermion/CAR.lean) is the corresponding anticommutator. The neighboring continuum field identities require separate arguments. |
| [Canonical ensemble](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/statmech/statmech.rst#L16-L30) | For a finite Hermitian Hamiltonian [`QM.Thermal.partition_sum`](../QM/Thermal/Gibbs.lean) gives the spectral sum. [`QM.Thermal.helmholtz_partition`](../QM/Thermal/Temperature.lean) gives −kT log Z for k, T > 0. |
| [Ideal fermions](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/fermi.rst#L4-L16) | [`QM.Thermal.Fermi.grand_log_sum` and `grand_partition_product`](../QM/Thermal/GrandPartition.lean) describe a finite one-particle Hermitian matrix. Multiplying log Z by −1/β for β ≠ 0 yields the discrete grand potential. The subsequent Thomas–Fermi approximation is outside those claims. |

See [the historical editions](Historical.md) for the early work of Bohr, Planck, Kramers and Holst, [the course guide](Notes.md) for other registered lecture texts and [the classic books](Classics.md) for the separate print-edition registry.
