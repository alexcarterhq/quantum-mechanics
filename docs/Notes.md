# Lecture notes and course guides

These 19 courses and presentations contain 284 TeX files and 24,098
searchable passages. Topics include Hilbert spaces, atomic structure,
spectroscopy, second quantization, scattering and path integrals.
Seventeen courses and presentations use English. The scattering text uses
Chinese and one quantum mechanics course uses Italian.

Look up each course by its key in the [edition registry](../sources/reading.json).
The courses have no arXiv identifiers. The same applies to the three original
teaching editions, [two modern textbook selections](Books.md) and
[eleven historical editions](Historical.md).

## Retrieve a section

The [book reader](../sources/notes.py) needs only the edition you want to read. From the project root, fetch one or more of the keys listed below.

```sh
python3 -m sources --fetch --only osborne evangelista
python3 -m sources --fetch --only mqm evangelista-chem331 lippitz mancino-manybody mancino-path
python3 -m sources --fetch --only tbt-scattering ingold zheng seago-qt seago-symmetry seago-qft seago-stat
python3 -m sources --fetch --only weil wang frangi rocchietti-qm rocchietti-qft
python3 -m sources.notes osborne --headings --contains Coulomb
python3 -m sources.notes osborne --path lec16.tex --lines L40
python3 -m sources.notes evangelista --headings --contains quantization
python3 -m sources.notes evangelista --path second-quantization/second-quantization.tex --lines L135-L151
python3 -m sources.notes mqm --path 'Lecture Notes Mathematical Quantum Mechanics.tex' --lines L938-L952
python3 -m sources.notes evangelista-chem331 --path 13-HydrogenAtom/HydrogenAtom.tex --lines L188-L193
python3 -m sources.notes lippitz --path 2_quantum/4_cavity_strong_coupling/strong.tex --lines L129-L154
python3 -m sources.notes mancino-manybody --path 1-1-weakly_interacting_bose_gas.tex --lines L77-L80
python3 -m sources.notes mancino-path --path 3_1_path_integrals.tex --lines L296-L310
python3 -m sources.notes tbt-scattering --headings --contains 谱定理
python3 -m sources.notes tbt-scattering --path ch03_ScatteringOperator_1P.tex --lines L195-L233 --limit 40
python3 -m sources.notes ingold --path presentation/feynman-intro.tex --lines L1059-L1073
python3 -m sources.notes zheng --path path_integral_isomorphism.tex --lines L37-L54
python3 -m sources.notes seago-stat --path statphys.tex --lines L1020-L1040
python3 -m sources.notes weil --path Lectures/lec23.tex --lines L46-L58
python3 -m sources.notes wang --path root/13:hydrogen_atom.tex --lines L91
python3 -m sources.notes frangi --path 'Theory/4 - Approximation Methods for Stationary States.tex' --lines L117-L131
python3 -m sources.notes rocchietti-qm --path lessons/lez25_260521.tex --lines L51-L76
python3 -m sources.notes rocchietti-qft --path lessons/les16_2210.tex --lines L56-L64
```

The first four commands check out pinned revisions and index TeX without compiling it. Drop `--fetch` for an offline import from existing checkouts. Both tools accept `--db PATH` to use a separate catalog, including an initially empty database for the import. The reader opens an existing database read-only and checks its stored revision, edition digest and file fingerprints against the registry.

- The other keys are `spins-first`, `madsen` and `schuller`.
- Use `--headings` to list chapter and section titles. Add `--path` to narrow the search to a single file. The returned paths are relative to the registered edition root.
- `--lines L40` returns the entire block containing line 40. In this example the block spans lines 39–42. A range returns each overlapping block. Comment-only and blank lines may have no passage.
- Each result includes the pinned GitHub link, line range and file SHA-256. The result includes the edition digest separately. Use `--limit` and `--offset` to page through results.

## Tobias J. Osborne, Theoretical Physics C

The [course at Leibniz Universität Hannover][osborne] is the English edition of version 0.3, a translation of the German course. The [English master][master] identifies Tobias J. Osborne. The 22 lecture files yield 797 passages. The [AGPL-3.0-or-later terms][osborne-license] apply to the lecture notes. The project excludes third-party material from that grant.

| Lecture and source | What to compare in Lean |
| --- | --- |
| 4, [Hermitian versus self-adjoint](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec04.tex#L60-L63) and 5, [diagonalization](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec05.tex#L55-L68) | The spectral decomposition in lecture 5 concerns finite matrices. Unbounded operators require explicit domains and self-adjointness. |
| 6, [qubit density matrix](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec06.tex#L35-L43) | [`QM.Tomography.bloch_ball`](../QM/Tomography.lean) gives the equivalent unit-ball test after Bloch parametrization. |
| 12, [oscillator energies](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec12.tex#L110-L127) | [`QM.Wave.Oscillator.eigenvalue_iff`](../QM/Wave/Oscillator.lean) characterizes the levels, with the ground state at n = 0. |
| 16, [Coulomb levels](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec16.tex#L30-L47) and [angular indices](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec16.tex#L61-L65) | The printed principal quantum number is Lean's n + 1. [`QM.Coulomb.energy_formula` and `bound_subspace`](../QM/Coulomb/Hydrogen.lean) give the energy and, for attractive coupling, a subspace of dimension (n + 1)². The subspace theorem alone supplies a lower bound on degeneracy. |
| 22, [canonical state and entropy](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec22.tex#L45-L67) | [`QM.Thermal.entropy_gibbs` and `entropy_maximum`](../QM/Thermal/Variational.lean) address the finite system at fixed mean energy. The dimensionless entropy in Lean corresponds to the lecture's entropy divided by Boltzmann's constant. |

## Francesco A. Evangelista, Notes on Electronic Structure Theory

[Emory University CHEM 532][evangelista] is a graduate course. The [master file][chem-master] identifies the author and license and gives the chapter order. Its displayed date is generated at compilation, so the edition is pinned by commit `635c9df4951c89b6beb85dfaf546ffa9ad615df0`. Fifteen chapter files and the master yield 1,383 passages. The notes carry [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). Respect the noncommercial restriction.

| Source | What to compare in Lean |
| --- | --- |
| [Normalized Slater determinants](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/electronic-wavefunctions/electronic-wavefunctions.tex#L326-L346) | [`QM.Fermion.slater_first_quantized`](../QM/Fermion/Slater.lean) relates the fermionic Fock-space overlaps to those of antisymmetric first-quantized states. |
| [Occupation basis](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/second-quantization/second-quantization.tex#L27-L67) and [signed creation and annihilation](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/second-quantization/second-quantization.tex#L69-L133) | [`QM.Fermion.ladder_ket`](../QM/Fermion/Ladder.lean) uses a finite ordered mode set. The sign is fixed by the parity of occupied earlier modes. |
| [Anticommutators and adjoints](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/second-quantization/second-quantization.tex#L135-L151) | [`car_annihilate` and `car_mixed`](../QM/Fermion/CAR.lean) verify the displayed anticommutators. The plus sign in the final equation is essential. |
| [One-body operators](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/second-quantization/second-quantization.tex#L153-L168) | [`QM.Fermion.dGamma` and `dGamma_oneParticle`](../QM/Fermion/OneBody.lean) give the operator sum and its restriction to one particle. |
| [Hartree–Fock energy minimization](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/hartree-fock/hartree-fock.tex#L36-L64) | Further reading on the restriction of the trial space to single determinants. The overlap identity alone does not prove self-consistency or convergence of that iteration. |

## Mathematical Quantum Mechanics, LMU Munich

`mqm` groups three files and 532 passages from the winter 2016/17 course. [Martin Peev's unofficial lecture notes](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/Lecture%20Notes%20Mathematical%20Quantum%20Mechanics.tex#L370-L375) credit Heinz Siedentop and Robert Helling as lecturers. The [README](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/README.md) records corrections by Robert Helling and disclaims completeness. The separately titled course supplements on Thomas–Fermi theory and stability do not name an author in their TeX title blocks. The repository includes [GPL version 2](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/LICENSE).

| Source | What to compare in Lean |
| --- | --- |
| [Symmetry and self-adjointness](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/Lecture%20Notes%20Mathematical%20Quantum%20Mechanics.tex#L519-L531) | A symmetric operator must have the same domain as its adjoint to be self-adjoint. This matters in [Stone's theorem](../QM/Stone.lean). |
| [Hardy inequality](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/Lecture%20Notes%20Mathematical%20Quantum%20Mechanics.tex#L853-L858) and [Kato–Rellich theorem](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/Lecture%20Notes%20Mathematical%20Quantum%20Mechanics.tex#L938-L952) | [`QM.Coulomb.potential_relative_bound` and `essentially_self_adjoint`](../QM/Coulomb/Operator.lean) treat the Coulomb potential on the chosen core. The Hardy constant 1/4 in the notes is for three dimensions. |
| [Hydrogen relative bound and domain](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/Lecture%20Notes%20Mathematical%20Quantum%20Mechanics.tex#L957-L1025) | The notes use −Δ − Z/‖x‖. In L1016 read the inequality on the domain of −Δ, since the right side needs Δψ in L². [`QM.Coulomb.domain_eq_kinetic`](../QM/Coulomb/Domain.lean) identifies the closed Hamiltonian domain with that of the closed kinetic operator. The printed H² identification requires the separate free operator characterization. |
| [Thomas–Fermi lower bound and minimizer](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/tf.tex#L206-L226) and [Lieb–Thirring inequality](https://github.com/atdotde/mqmnotes/blob/25ab898ada7edbc432ef07eaabded9899a123bfb/stability_hf.tex#L117-L130) | Further reading on density functionals and many-body stability. These are different problems from the one-electron Coulomb bound. |

## Francesco Evangelista, Physical Chemistry I

`evangelista-chem331` is the [Emory University CHEM 331 course](https://github.com/fevangelista/CHEM331-PhysicalChemistryI/blob/aa4480e92e595378418669c54a79158ed6d05023/Main/chem331-notes.tex#L1-L16) at the 2017-12-04 revision. The 14 chapters and master yield 650 passages. The license is [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). The graduate CHEM 532 course above has its own source key and independent digest.

* [Hydrogen quantum numbers and degeneracy](https://github.com/fevangelista/CHEM331-PhysicalChemistryI/blob/aa4480e92e595378418669c54a79158ed6d05023/13-HydrogenAtom/HydrogenAtom.tex#L158-L193) gives n² for the spatial eigenspace. [`QM.Coulomb.multiplicity`](../QM/Coulomb/Multiplicity.lean) proves this exact dimension for attractive coupling with the principal quantum number written n + 1 in Lean. Counting spin would change the result.
* [Exchange symmetry and exclusion](https://github.com/fevangelista/CHEM331-PhysicalChemistryI/blob/aa4480e92e595378418669c54a79158ed6d05023/14-ManyElectronAtoms/ManyElectronAtoms.tex#L19-L49) uses the full one-particle label, including spin. [`QM.Identical.exclusion`](../QM/Identical.lean) derives vanishing at a repeated label from antisymmetry. It does not derive the spin–statistics connection.

## Markus Lippitz, Experiments in Spectroscopy

`lippitz` has 24 TeX files and 1,479 passages. The [citation file](https://github.com/Lippitz-Lab/Spectroscopy/blob/ca1690f43093cf4e2ae164c73e5c99e9a1606e59/CITATION.cff) identifies the author, DOI [10.5281/zenodo.6121357](https://doi.org/10.5281/zenodo.6121357) and [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) license. This index uses the 2024-07-04 repository revision. Some chapters have later dates than the winter 2021/22 course named in the citation file.

| Source | What to compare in Lean |
| --- | --- |
| [Bloch vector and inverse matrix](https://github.com/Lippitz-Lab/Spectroscopy/blob/ca1690f43093cf4e2ae164c73e5c99e9a1606e59/2_quantum/1_rabi/rabi.tex#L184-L205) | The source has a sign inconsistency. For Hermitian ρ, i(ρ₀₁ − ρ₁₀) equals **−2 Im ρ₀₁**. The following vector prints a plus. The inverse matrix agrees with [`QM.Tomography.coordinates` and `density_coordinates`](../QM/Tomography.lean), which use 2 Im ρ₁₀. |
| [Rotating frame](https://github.com/Lippitz-Lab/Spectroscopy/blob/ca1690f43093cf4e2ae164c73e5c99e9a1606e59/2_quantum/1_rabi/rabi.tex#L244-L255) and [resonant oscillations](https://github.com/Lippitz-Lab/Spectroscopy/blob/ca1690f43093cf4e2ae164c73e5c99e9a1606e59/2_quantum/1_rabi/rabi.tex#L281-L285) | For a constant resonant drive the notes give ρ₀₀ = cos²(Ωt/2). [`QM.Spin.prob_zMinus_psi`](../QM/Spin.lean) gives the complementary population sin²(ωt/2). The population is insensitive to the sign of the frequency, while the transverse Bloch coordinate is sensitive. |
| [Damping and dephasing](https://github.com/Lippitz-Lab/Spectroscopy/blob/ca1690f43093cf4e2ae164c73e5c99e9a1606e59/2_quantum/1_rabi/rabi.tex#L319-L330) | [`QM.Dephasing.populations` and `coherence`](../QM/Dephasing.lean) specialize to pure dephasing, with unchanged populations and γ = 1/T₂★ for positive T₂★. |
| [Jaynes–Cummings Hamiltonian and spectrum](https://github.com/Lippitz-Lab/Spectroscopy/blob/ca1690f43093cf4e2ae164c73e5c99e9a1606e59/2_quantum/4_cavity_strong_coupling/strong.tex#L105-L154) | Further reading on reduction to pairs of states at each positive excitation number. Treat the zero-excitation state separately. The displayed real-coupling block has off-diagonal g√n after factoring out ℏ. |

## Gioele Mancino, University of Bologna

Both entries use [student notes](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/README.md) under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). Their shared sparse checkout covers both chapter trees and author metadata. The parser gives each course its own root, file fingerprints and edition digest. The author warns that the notes may contain errors.

* `mancino-manybody` is [Quantum Many Body Theory, 2026/27](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/Quantum%20Many%20Body%20Theory/preamble/macros.tex#L2-L7), an in-progress course taught by Marcello Dalmonte. Its 12 chapter-directory files yield 1,508 passages. The [ideal condensate](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/Quantum%20Many%20Body%20Theory/chapters/1-1-weakly_interacting_bose_gas.tex#L77-L80) uses the normalization 1/√N!. [`QM.Boson.norm_power_sq`](../QM/Boson/Condensate.lean) gives the squared norm N! for repeated creation in a normalized orbital in a finite mode space. The [Bogoliubov ansatz](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/Quantum%20Many%20Body%20Theory/chapters/1-1-weakly_interacting_bose_gas.tex#L207-L221) concerns a separate interacting approximation. [The footnote](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/Quantum%20Many%20Body%20Theory/chapters/1-1-weakly_interacting_bose_gas.tex#L59) cites [Tasaki 1812.10732v5](https://arxiv.org/abs/1812.10732v5).
* `mancino-path` is [Relativistic Quantum Mechanics and Path Integrals, 2025/26](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/Relativistic%20Quantum%20Mechanics%20and%20Path%20Integrals/preamble/macros.tex#L2-L7), taught by Fiorenzo Bastianelli. Its 14 chapter-directory files yield 1,517 passages. Compare the [free-particle kernel and Schrödinger equation](https://github.com/gioelemanci/Theoretical-Physics---Notes/blob/7c384446db4ef9feb48332e428be649698ff1106/Relativistic%20Quantum%20Mechanics%20and%20Path%20Integrals/chapters/3_1_path_integrals.tex#L296-L310) with [`QM.Wave.FreeParticle.propagator_derivative`](../QM/Wave/Operators.lean), a strong derivative result for initial data in the Hamiltonian domain. The note's formal time-sliced integral requires separate justification.

## TBT, 散射理论讲义笔记 / Lecture Notes on Scattering Theory

`tbt-scattering` indexes the [17-chapter Chinese TeX edition](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/main.tex#L95-L126) and its master at the 2026-10-18 revision, giving 3,677 passages. The author signs the title page "TBT". The [license note](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/README.md#L49-L51) assigns CC BY 4.0 to the text and MIT to code. The separate computational course and code are excluded.

| Source | What to compare in Lean |
| --- | --- |
| Ch. 2, [spectral measure and domain](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch02_Hilbert.tex#L301-L309), [Stone's theorem](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch02_Hilbert.tex#L385-L400) | [`QM.Spectral.domain_iff_second_moment`](../QM/Spectral.lean) characterizes the domain via the scalar measure. [`generator_at_zero`](../QM/Stone.lean) retains ℏ where the notes set ℏ = 1. |
| Ch. 2, [RAGE theorem](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch02_Hilbert.tex#L455-L474) | The continuous subspace gives decay in time average for compact probes. Absolute continuity gives pointwise decay. Line 474 needs a correction. Multiplication by a ball indicator on L² of Euclidean space gives an infinite-rank projection, so it cannot be compact. A local compactness argument needs an additional regularizing factor or an appropriate energy restriction. |
| Ch. 3, [sign convention](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L9-L16), [comparison derivative](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L170-L193), [Gaussian estimate](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L195-L233), [Cook criterion](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L644-L706) | Here Ω₊ is **incoming**, with time tending to −∞. [`QM.WaveOperators.cook`](../QM/WaveOperators/Cook.lean) takes a tail bound for each test vector. For an L² potential in three dimensions the Gaussian bound falls as `∣t∣⁻³ᐟ²`. [`Particle.exists_wave` and `wave_error`](../QM/WaveOperators/ShortRange.lean) give existence and a quantitative packet bound. Extending the limit from a dense family uses isometry. This does not require integrability on every initial state. |
| Ch. 3, [intertwining](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L297-L325), [asymptotic completeness](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L418-L441), [unitarity](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L528-L551) | [`WaveOperator.intertwines`](../QM/WaveOperators/Range.lean) transports the evolution. [`Particle.S_unitary_iff`](../QM/WaveOperators/ShortRange.lean) needs equality of the two ranges for unitarity. The stronger decomposition including the bound subspace in L425–426 is an additional statement. See [the small-potential result](WaveOperators.md). |
| Ch. 10, [first Born approximation](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch10_BornSeries.tex#L101-L121), [interaction-picture Dyson expansion](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch10_BornSeries.tex#L320-L366) | L337–342 gives the first integral of the interaction-picture potential with ℏ = 1. [`Localizer.firstBorn_error`](../QM/WaveOperators/Born.lean) controls the remainder for test states satisfying the probe conditions. The printed plane-wave matrix elements use generalized states. |
| Ch. 13, [Dollard modification](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L119-L148), [Rutherford cross section](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L294-L303), [bound energies](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L513-L530) | A bare Coulomb tail is outside the L² hypothesis above. Compare L523–530 with [`QM.Coulomb.energy_formula`](../QM/Coulomb/Hydrogen.lean). The pole argument at L518–521 contains a sign error. For positive ηᵦ the pole condition is ℓ + 1 **−** ηᵦ = −nᵣ. |

## Path-integral presentations

`ingold` is [Gert-Ludwig Ingold's 2019 Bad Honnef Physics School presentation](https://github.com/gertingold/feynman-intro/blob/9fbaaaa0af4de3bbec266bf298c383ad70160056/presentation/feynman-intro.tex#L34-L46), *Introduction to Feynman path integrals*. The presentation and seven exercises yield 278 passages. The [CC BY 4.0 terms](https://github.com/gertingold/feynman-intro/blob/9fbaaaa0af4de3bbec266bf298c383ad70160056/LICENSE.rst) exclude use of the university logos for other purposes. The [reading list](https://github.com/gertingold/feynman-intro/blob/9fbaaaa0af4de3bbec266bf298c383ad70160056/presentation/feynman-intro.tex#L1149-L1159) cites [quant-ph/0208026](https://arxiv.org/abs/quant-ph/0208026). This is a bibliographic link, separate from the slide edition.

* [Free-particle evolution in momentum space](https://github.com/gertingold/feynman-intro/blob/9fbaaaa0af4de3bbec266bf298c383ad70160056/presentation/feynman-intro.tex#L211-L227) gives the phase multiplying each momentum component. Compare [`QM.Wave.FreeParticle.propagator_apply`](../QM/Wave/Fourier.lean) with p = 2πℏξ in cyclic frequency.
* [Infinite-well energies](https://github.com/gertingold/feynman-intro/blob/9fbaaaa0af4de3bbec266bf298c383ad70160056/presentation/feynman-intro.tex#L685-L701) use j starting at 1. [`QM.Wave.Well.energy_formula`](../QM/Wave/Well.lean) uses j = n + 1.
* [Oscillator kernel and phase](https://github.com/gertingold/feynman-intro/blob/9fbaaaa0af4de3bbec266bf298c383ad70160056/presentation/feynman-intro.tex#L1059-L1073) at the first quarter period gives the phase exp(−iπ/4). [`QM.Wave.Oscillator.quarter_kernel`](../QM/Wave/FourierKernel.lean) proves this integral representation for integrable L² inputs almost everywhere. The notes' general-time formula requires a separate treatment when sin(ωt) = 0.

`zheng` contains 22 frame files and 218 passages from [Qijing Zheng's USTC presentation dated 2019-12-30](https://github.com/QijingZheng/introduction_to_imaginary-time_path_integrals/blob/770096cf98b4df564c9b87b85e34c791b3f03a06/intro_iph.tex#L11-L41). The [repository license](https://github.com/QijingZheng/introduction_to_imaginary-time_path_integrals/blob/770096cf98b4df564c9b87b85e34c791b3f03a06/LICENSE) is GPL version 3. The [imaginary-time splitting](https://github.com/QijingZheng/introduction_to_imaginary-time_path_integrals/blob/770096cf98b4df564c9b87b85e34c791b3f03a06/frames/path_integral_isomorphism.tex#L37-L54) places a kinetic step between two half potential steps. [`QM.ProductFormula.strang_step_error`](../QM/ProductFormula/Strang.lean) gives a related cubic error estimate for real-time evolution with bounded self-adjoint generators. It does not justify the displayed unbounded heat-kernel approximation.

## Willoughby Seago, Edinburgh MPhys notes

These [personal student notes](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/README.md) come from the University of Edinburgh theoretical physics MPhys. The repository contains [GPL version 3](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/LICENSE). The checkout preserves each course as a separate edition. Dates below follow the TeX title pages. The four courses contribute 18 files and 7,156 passages.

| Key and course | Source passage and local comparison |
| --- | --- |
| `seago-qt`, Quantum Theory, 2021-09-20 | [Composition of free amplitudes](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Quantum-Theory/quantum-theory-notes.tex#L1398-L1404) corresponds at operator level to [`QM.Wave.FreeParticle.propagator_add`](../QM/Wave/Fourier.lean). [Oscillator action](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Quantum-Theory/quantum-theory-notes.tex#L1496-L1499) gives the phase numerator in Ingold's formula. |
| `seago-symmetry`, Symmetries of Quantum Mechanics, 2022-01-17 | [Pauli's hydrogen atom](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Symmetries-of-Quantum-Mechanics/soqm.tex#L1204-L1237) motivates the n² degeneracy via hidden symmetry. Compare [`QM.Coulomb.multiplicity`](../QM/Coulomb/Multiplicity.lean), which counts an exhaustive basis of modes. The conserved Runge–Lenz vector here is particular to the Coulomb Hamiltonian. General spherical symmetry alone does not imply its conservation. |
| `seago-stat`, Statistical Physics, 2022-01-18 | [Energy fluctuations](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Statistical-Physics/statphys.tex#L1020-L1040) imply Cᵥ = Var(E)/(kT²). The last step at L1024 reverses the sign of the variance. The corrected sign agrees with L1034–1040 and [`QM.Thermal.heatCapacity_fluctuation`](../QM/Thermal/Temperature.lean) for finite systems with k, T positive. |
| `seago-qft`, Quantum Field Theory, 2022-09-20 | [Oscillator commutator](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-5/Quantum-Field-Theory/qft.tex#L1371-L1381) and [fermionic mode anticommutators](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-5/Quantum-Field-Theory/qft.tex#L5654-L5664) connect to [`QM.Boson.ccr`](../QM/Boson/CCR.lean) and [`QM.Fermion.car_mixed`](../QM/Fermion/CAR.lean). The local finite-mode laws use Kronecker deltas. The field expressions with Dirac deltas require a distributional formulation. |

## Student notes from UBC, MIT OpenCourseWare, UC3M and Turin

These five editions add 112 TeX files and 4,903 passages. Each repository
includes the MIT license for the notes. The authors' grants do not extend
to the underlying lectures, textbooks or third-party illustrations.
The sparse checkouts retain the licenses and source descriptions. These
are independent student accounts. The links and caveats below distinguish
each author's statements from the exact local theorems.

### Rio Weil, Graduate Quantum Mechanics I

The [title and introduction](https://github.com/RioWeil/PHYS500-notes/blob/84c2339c8a5eb2e4948f48aeacc71f5b9246131d/p500-notes.tex#L9-L23) identify
Weil and UBC's PHYS 500. The [license](https://github.com/RioWeil/PHYS500-notes/blob/84c2339c8a5eb2e4948f48aeacc71f5b9246131d/LICENSE) dates from 2022.
The `weil` edition includes the master file and 31 lectures.

- [Lecture 23](https://github.com/RioWeil/PHYS500-notes/blob/84c2339c8a5eb2e4948f48aeacc71f5b9246131d/Lectures/lec23.tex#L46-L58) gives a geometric phase of minus half the solid angle for the indicated spin eigenstate. On a great circle the phase factor is −1. [`QM.Adiabatic.berry_holonomy`](../QM/Adiabatic/Holonomy.lean) proves this factor for a normalized horizontal ground ket in the rotating two-level model, when the angle traversed is 2π.
- [Lecture 25](https://github.com/RioWeil/PHYS500-notes/blob/84c2339c8a5eb2e4948f48aeacc71f5b9246131d/Lectures/lec25.tex#L6-L10) uses the Fourier transform of the potential in the first Born approximation, with q = (p_f − p_i)/ℏ. [`QM.WaveOperators.Localizer.firstBorn_inner`](../QM/WaveOperators/Optical.lean) is a statement about square-integrable wave packets with localization hypotheses. A plane-wave cross section requires additional scattering theory.

### Daniel Wang, Quantum Mechanics I

The [author](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/main.tex#L27-L30) describes a 2024–25 independent
study of Barton Zwiebach's 2016 MIT OpenCourseWare course 8.04 in the
[preface](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/root/preface.tex#L7-L9), which also cites Griffiths.
See the [license](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/LICENSE) and
[independent-study notice](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/README.md#L32-L35). The `wang`
edition includes the master file, preface and 14 chapters.

- [Chapter 10](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/root/10%3Ascattering_states.tex#L34-L36) uses the transmitted-to-incident wave-number ratio in the flux balance at a step. The [rectangular-barrier proof](../QM/Scattering/Wave.lean) uses equal exterior wave numbers and unit transmitted amplitude in `incident_balance_from_current`.
- Chapter 13 gives the [hydrogen energies](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/root/13%3Ahydrogen_atom.tex#L48-L54) and [orbital degeneracy](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/root/13%3Ahydrogen_atom.tex#L91). The intermediate definition of κ² on line 54 has an extra power of the Bohr radius compared with line 48. The final energy scales as −1/n². Compare [`QM.Coulomb.rydberg_spectrum`](../QM/Coulomb/Spectrum.lean) with [`QM.Coulomb.multiplicity`](../QM/Coulomb/Multiplicity.lean) for attractive coupling. Principal n ≥ 1 corresponds to index n − 1 in the multiplicity theorem. The complex dimension is n² without spin.

### Bernat Frangi Mahiques, Advanced Quantum Mechanics

The [title page](https://github.com/bfrangi/advanced-quantum-mechanics-notes/blob/2ce8531ef3fc39071095343ada4534b435a01a72/main.tex#L4-L19) and
[provenance](https://github.com/bfrangi/advanced-quantum-mechanics-notes/blob/2ce8531ef3fc39071095343ada4534b435a01a72/README.md#L65-L75) identify the autumn 2023
UC3M course and sources by Cohen-Tannoudji and collaborators and by
Zettili. See the [course description](https://github.com/bfrangi/advanced-quantum-mechanics-notes/blob/2ce8531ef3fc39071095343ada4534b435a01a72/README.md#L1-L8). The [license](https://github.com/bfrangi/advanced-quantum-mechanics-notes/blob/2ce8531ef3fc39071095343ada4534b435a01a72/LICENSE) applies to Frangi's own material.
The `frangi` edition includes the master file and theory chapters.

- [Chapter 2](https://github.com/bfrangi/advanced-quantum-mechanics-notes/blob/2ce8531ef3fc39071095343ada4534b435a01a72/Theory/2%20-%20Postulates%20of%20Quantum%20Mechanics.tex#L21-L32) sums squared coefficients in a degenerate eigenspace. [`QM.Measurement.born_projection`](../QM/Measurement.lean) gives the squared norm of the corresponding orthogonal projection on a unit vector.
- [Chapter 4](https://github.com/bfrangi/advanced-quantum-mechanics-notes/blob/2ce8531ef3fc39071095343ada4534b435a01a72/Theory/4%20-%20Approximation%20Methods%20for%20Stationary%20States.tex#L117-L131) identifies the first-order shift with the expectation of the perturbation. [`QM.Perturbation.firstOrder_energy`](../QM/Perturbation.lean) treats a bounded self-adjoint unperturbed operator with a continuous eigenvector branch normalized at zero. It derives the energy derivative without assuming a power series.

### Paolo Rocchietti March, University of Turin

The two courses share a [license](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/LICENSE) and a checkout.
The author identifies both as [completed notes](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/README.md#L6-L10).
The Italian [Meccanica Quantistica II title page](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/LT_courses/mq2/latex_source/mq2.tex#L71-L75)
credits Marialuisa Frau's 2025–26 course. The English
[Introduction to Quantum Field Theory title page](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/intro_QFT/intro_QFT.tex#L212-L216)
credits M. Boglione and says 2026–27. Its
[preface](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/intro_QFT/preface.tex#L1-L5) instead prints 2026/2026
and warns of possible errors.

- `rocchietti-qm`, [lesson 19](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/LT_courses/mq2/latex_source/lessons/lez19_260504.tex#L39-L50) states the optical theorem in the plane-wave convention with Im f(0). [`QM.WaveOperators.Localizer.optical_forward`](../QM/WaveOperators/Optical.lean) proves a second-order packet identity with the S − I convention. It relates −2 times the real part of the second coefficient to the squared norm of the first scattered packet.
- [Lesson 25](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/LT_courses/mq2/latex_source/lessons/lez25_260521.tex#L51-L76) has the CHSH minus sign on AB′. Exchange Alice's two settings to obtain [`QM.Bell.chsh`](../QM/Bell.lean). The classical bound is 2. Line 67 mistakenly subtracts two identical sine squares. For the displayed singlet correlation −cos θ the difference should be sin²(θ/2) − cos²(θ/2). The local proof of `chsh_exact` obtains 2√2 independently on Φ⁺.
- `rocchietti-qft`, [lesson 16](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/intro_QFT/lessons/les16_2210.tex#L20-L33) gives the number operator and its eigenvalues. The repeated creation operator on line 29 needs an n-th power. [Lines 56–64](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/intro_QFT/lessons/les16_2210.tex#L56-L64) describe commuting creation operators. [`QM.Boson.cre_ann_e` and `cre_commute`](../QM/Boson/CCR.lean) use finitely many modes on the invariant occupation core. The continuum field also requires distributional normalization.

The sparse checkouts retain author and license evidence. Figures, TeX packages and interactive web material are outside the parsed text. Raw checkouts and extracted passages are local. A source link identifies the material used for comparison. Lean verifies each theorem under its own hypotheses.

[osborne]: https://github.com/tobiasosborne/theoretical-physics-C/tree/267293f35d261c74d6d354db311a89fa3b15f47f
[master]: https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/TheoreticalPhysicsC.tex#L28-L34
[osborne-license]: https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/README.md#licence
[evangelista]: https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/tree/635c9df4951c89b6beb85dfaf546ffa9ad615df0
[chem-master]: https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/Main/chem532-notes.tex#L1-L25
