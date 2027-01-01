# Physics claims and their sources

Each entry lists a claim, its assumptions, the source passage and the corresponding Lean definitions and theorems. Postulates describe the physical model. Some proofs strengthen a result in the source or derive a prediction for a particular case.

Use [claims.json](claims.json) to check the file hash and locate the lines, PDF pages or HTML fragments. The [verification guide](README.md#checking-the-claims) explains how to check the sources and run Lean.

## Spin

### spin.pauli · convention

The three Pauli operators are Hermitian involutions and X times Y equals iZ.

Use the ordered computational basis, with the upper right entry of Y equal to −i.

[Jesús Rubio, chapter2.tex, lines 188–203](https://github.com/rubiojimenez/nonasymptotic-quantum-metrology/blob/f1fc8318396866fdfd2a1341cbf63e82e07c9074/thesis/chapters/chapter2.tex#L188-L203) · [arXiv 1912.02324](https://arxiv.org/abs/1912.02324)

`QM.Spin.isSelfAdjoint_pauliX`, `QM.Spin.isSelfAdjoint_pauliY`, `QM.Spin.isSelfAdjoint_pauliZ`, `QM.Spin.pauliX_sq`, `QM.Spin.pauliY_sq`, `QM.Spin.pauliZ_sq`, `QM.Spin.pauliX_mul_pauliY`

### spin.binary · specialization

The projector (I − Z)/2 fixes exactly the vectors satisfying Zv = −v.

The first basis vector has positive Z eigenvalue. This projector complements the source’s binary variable (I + Z)/2.

[Nike Dattani, Book_about_Quadratization.tex, lines 231–244](https://github.com/HPQC-LABS/Book_About_Quadratization/blob/11b8863005e153c85bb6af17ab89eb197cefd2ab/Volume_1/Book_about_Quadratization.tex#L231-L244) · [arXiv 1901.04405](https://arxiv.org/abs/1901.04405)

`QM.Spin.zMinus_fixed_iff`, `QM.Spin.isStarProjection_zMinus`

### spin.projectors · specialization

The two spin event operators are orthogonal projections.

Work in a finite-dimensional complex Hilbert space. Use the equivalent self-adjoint idempotent characterization of a positive idempotent.

[Vincent Russo, preliminaries.tex, line 123](https://github.com/vprusso/phd_thesis/blob/d68b221c1db61ffb146c18d3027681ee0eb0fe29/thesis/preliminaries.tex#L123-L123) · [arXiv 1704.07375](https://arxiv.org/abs/1704.07375)

`QM.Spin.isStarProjection_zMinus`, `QM.Spin.isStarProjection_yPlus`

### spin.born · postulate

An ideal projection has weight equal to the squared norm of the projected state.

Interpret weights as probabilities for normalized states and orthogonal projections.

[QuadriviumPress, ch-02-states-amplitudes.md, lines 330–348](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-02-states-amplitudes.md#L330-L348)

`QM.Spin.prob`, `QM.Projective.weight`, `QM.Projective.expectation`, `QM.Projective.probability`

### spin.repeat · consequence

After selecting a positive-weight outcome, the updated state is normalized and the same immediate ideal measurement repeats that result with certainty.

Use the normalized projected vector for the selected outcome. The operator is an orthogonal projection and the selected weight is positive.

[QuadriviumPress, ch-03-operators-measurement.md, lines 313–349](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L313-L349)

`QM.Spin.postSelect`, `QM.Spin.norm_postSelect`, `QM.Spin.prob_repeat`, `QM.Projective.select`, `QM.Projective.select_normalized`, `QM.Projective.certain_on_repeat`

### spin.rotation · convention

Preparation in +z followed by evolution around x gives flip probability sin²(ωt/2). Reversing the field changes the sign of the imaginary component.

For positive ℏ the model uses H = ℏωX/2. The source uses the opposite sign, obtained by substituting −ω.

[QuadriviumPress, ch-04-time-evolution.md, lines 574–592](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L574-L592)

`QM.Spin.hasDerivAt_psi`, `QM.Spin.prob_zMinus_psi`, `QM.Spin.hamiltonian_reverse`, `QM.Spin.psi_reverse`, `QM.Spin.reverse_probabilities`, `QM.Experiment.ket_eq`, `QM.Experiment.unique_history`, `QM.Experiment.equation`, `QM.Experiment.ket_unit`

### spin.interference · prediction

For the positive-sign Hamiltonian, at ωt = π/2 a direct +y test has probability zero. Inserting and selecting −z yields conditional probability 1/2 and joint probability 1/4.

Apply the Born rule to the coherent spinor. For the sequential experiment use an immediate ideal update after the first outcome. This is a derived test of the sign convention.

[QuadriviumPress, ch-04-time-evolution.md, lines 574–592](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L574-L592)

`QM.Spin.prob_yPlus_psi`, `QM.Spin.quarter_turn`, `QM.Spin.quarter_turn_sequential`, `QM.Experiment.predictions`, `QM.Experiment.trace_predictions`, `QM.Experiment.direction_test`, `QM.Experiment.ordered_test`

### spin.axis · convention

A spin rotation around a fixed unit axis is unitary. Rotation by 2π gives minus the identity and 4π restores the original ket.

Use the generator n·σ with unit n. The formal rotation takes the coefficient −i sin(θ/2), so the field convention in the source uses θ = −ωt.

[QuadriviumPress, ch-04-time-evolution.md, lines 539–565](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L539-L565)

`QM.Spin.rotation`, `QM.Spin.axis_sq`, `QM.Spin.isSelfAdjoint_axis`, `QM.Spin.rotation_add`, `QM.Spin.axis_rotation_mem_unitary`, `QM.Spin.rotation_two_pi`, `QM.Spin.rotation_four_pi`, `QM.Spin.hasDerivAt_rotation_apply`

### spin.tilted · prediction

After a rotation about (x,y,z) the negative Z probability is (1−z²) sin²(θ/2). The positive Y probability is (1−x sin θ+yz(1−cos θ))/2.

Start in the positive Z state, take a real unit axis and use the negative imaginary coefficient in the rotation operator.

[QuadriviumPress, ch-04-time-evolution.md, lines 539–572](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L539-L572)

`QM.Spin.rotation_x_initial`, `QM.Spin.prob_zMinus_rotation`, `QM.Spin.prob_yPlus_rotation`

### spin.multiplet · specialization

In the standard spin-j representation J² is the scalar j(j+1) and the eigenvalues of J_z are precisely j, j−1, …, −j.

Use ℏ = 1 and the standard finite multiplet with j = n/2 for a natural number n. This constructs the family, without classifying all representations.

[QuadriviumPress, ch-09-angular-momentum.md, lines 96–111](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L96-L111)

`QM.AngularMomentum.standard_Jsq_scalar`, `QM.AngularMomentum.magnetic_top`, `QM.AngularMomentum.magnetic_bottom`, `QM.AngularMomentum.magnetic_injective`, `QM.AngularMomentum.spinZ_selfAdjoint`, `QM.AngularMomentum.spinZ_ket`, `QM.AngularMomentum.spinZ_spectrum`

### spin.ladder · consequence

Adjacent magnetic levels are connected by raising and lowering with coefficient √((a+1)(n−a)). Raising vanishes at the highest level and lowering at the lowest.

Use the normalized basis for spin n/2 and ℏ = 1. The index a runs downward from magnetic value n/2 and is below n in the coefficient formula.

[QuadriviumPress, ch-09-angular-momentum.md, lines 187–205](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L187-L205)

`QM.AngularMomentum.standard_Jm_normalized`, `QM.AngularMomentum.standard_Jp_normalized`, `QM.AngularMomentum.standard_Jp_top`, `QM.AngularMomentum.standard_Jm_bottom`

### spin.magnetic · consequence

For a normalized spin-j vector each magnetic outcome has the squared modulus of its amplitude. The outcome probabilities sum to one and two different readings in immediate succession have zero joint weight.

The source gives a spin-one example. The formal statement uses the standard spin-n/2 basis, ℏ = 1 and ideal projective measurements of J_z.

[QuadriviumPress, ch-09-angular-momentum.md, lines 224–238](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L224-L238)

`QM.AngularMomentum.projector_isStarProjection`, `QM.AngularMomentum.projector_sum`, `QM.AngularMomentum.spinZ_spectral`, `QM.AngularMomentum.weight_eq`, `QM.AngularMomentum.weight_sum`, `QM.AngularMomentum.repeat_weight`

### spin.pauli_representation · specialization

The spin-half representation gives half the Pauli matrices for the three spin components. Their squared sum is 3/4 times the identity.

Use dimensionless angular momentum in the basis ordered by descending magnetic number.

[QuadriviumPress, ch-09-angular-momentum.md, lines 240–284](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L240-L284)

`QM.AngularMomentum.Half.Jx_eq`, `QM.AngularMomentum.Half.Jy_eq`, `QM.AngularMomentum.Half.Jz_eq`, `QM.AngularMomentum.Half.spinZ_one`, `QM.AngularMomentum.Half.zMinus_eq`, `QM.AngularMomentum.Half.spin_squared`

### spin.stern_gerlach · prediction

The positive output of an ideal analyzer in direction n has probability (1+n·r)/2. The opposite analyzer exchanges outputs. A transverse field gives the Bloch vector (0, −sin(ωt), cos(ωt)).

The direction is a real unit vector. The rotation uses H = ℏωX/2 and the positive Z preparation.

[QuadriviumPress, ch-03-operators-measurement.md, lines 668–686](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L668-L686)

`QM.Tomography.analyzer_projection`, `QM.Tomography.analyzer_complete`, `QM.Tomography.born_ket`, `QM.Tomography.stern_gerlach`, `QM.Tomography.precession_bloch`

### spin.addition · consequence

Two angular momenta combine with total spin running from |j₁−j₂| to j₁+j₂ in unit steps. The two-spin-half case gives total spin zero or one.

Use two standard finite multiplets and work in units ℏ = 1. The simultaneous eigenvalues refer to total J² and J_z.

[QuadriviumPress, ch-09-angular-momentum.md, lines 419–438](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L419-L438)

`QM.AngularMomentum.joint_spectrum`, `QM.AngularMomentum.total_channels`, `QM.AngularMomentum.two_halves_channels`

### spin.pair · prediction

The symmetric triplet and antisymmetric singlet form complementary total-spin outcomes. In the product preparation up then down each has probability one half.

Use two spin halves in the ordered product z basis and ideal measurements of total spin.

[QuadriviumPress, ch-09-angular-momentum.md, lines 557–608](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L557-L608)

`QM.AngularMomentum.TwoHalves.coordinates_total_squared`, `QM.AngularMomentum.TwoHalves.tripletTest_projection`, `QM.AngularMomentum.TwoHalves.singletTest_projection`, `QM.AngularMomentum.TwoHalves.tests_complete`, `QM.AngularMomentum.TwoHalves.tests_orthogonal`, `QM.AngularMomentum.TwoHalves.antiparallel`

### spin.orbit · prediction

For orbital angular momentum ℓ and spin one half, L·S has eigenvalues ℓ/2 and −(ℓ+1)/2. Only the first occurs when ℓ is zero. For a p orbital the values are 1/2 and −1.

Use dimensionless angular momenta with ℏ = 1 and a nonnegative integer orbital label.

[QuadriviumPress, ch-09-angular-momentum.md, lines 644–680](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L644-L680)

`QM.AngularMomentum.coupled_Jsq_dot`, `QM.AngularMomentum.spinDot_spectrum`, `QM.AngularMomentum.spin_orbit_spectrum`, `QM.AngularMomentum.p_orbital_spectrum`

### spin.tomography · reconstruction

The three positive X, Y and Z probabilities determine a spin density matrix uniquely when the centered data lie in the closed unit ball. The boundary corresponds to unit kets, determined up to one global phase.

Measure identically prepared subensembles in each setting. The centered coordinates are 2pᵢ − 1. No simultaneous measurement of the three spin components is assumed.

[QuadriviumPress, ch-03-operators-measurement.md, lines 417–442](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L417-L442)

`QM.Tomography.mixed_data_iff`, `QM.Tomography.measurements_eq_iff`, `QM.Tomography.pure_data_iff`

### spin.purity · criterion

The Bloch matrix is positive semidefinite exactly for ‖r‖ ≤ 1. Its purity is (1 + ‖r‖²)/2, with purity one exactly for pure states.

Use trace-one qubit matrices in the ordered Z basis. The Euclidean radius is computed from the three real spin expectations.

[D. A. Lidar, ToOQS_lectures.tex, lines 998–1028](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L998-L1028) · [arXiv 1902.00967](https://arxiv.org/abs/1902.00967)

`QM.Tomography.density_posSemidef_iff`, `QM.Tomography.purity_density`, `QM.Tomography.pure_iff_purity`

### spin.frequency_fit · worked example

The textbook probabilities (4/5, 1/10, 1/2) reconstruct a pure ket with relative amplitude (3−4i)/5. Data outside the unit ball have a unique equal-weight least-squares fit obtained by radial projection.

The fit minimizes the sum of squared errors for three equally weighted settings. Other noise models can lead to a different estimator.

[QuadriviumPress, ch-03-operators-measurement.md, lines 964–984](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L964-L984)

`QM.Tomography.example_tomography`, `QM.Tomography.reconstruction_error`, `QM.Tomography.least_squares_unique`, `QM.Tomography.three_certain_impossible`, `QM.Tomography.fit_three_certain`

### spin.pi_pulse · specialization

A constant resonant X drive flips an initially positive Z spin when its absolute pulse area reaches π. No smaller absolute area gives a state orthogonal to the initial state.

Use the two-level restriction of Eqs. (3)–(4), no coupling to a third level, zero detuning, zero quadrature drive and constant in-phase amplitude. This specialization omits leakage.

[F. Motzoi et al., 0901.0534.pdf](https://github.com/algotradingfervid/quantum-characterization-literature/blob/ca3f7a503bc3037ace156c1ab0c9c2e97b48beaf/01_gate_calibration/2009_motzoi_drag.pdf) · [arXiv 0901.0534v3](https://arxiv.org/abs/0901.0534v3) · [PDF page 2](https://raw.githubusercontent.com/algotradingfervid/quantum-characterization-literature/ca3f7a503bc3037ace156c1ab0c9c2e97b48beaf/01_gate_calibration/2009_motzoi_drag.pdf#page=2)

`QM.Spin.transverse_rotation`, `QM.Spin.transverse_overlap`, `QM.Spin.earliest_flip`

### spin.adiabatic · rotating spin

For a spin in a field of constant gap ℏω rotated by angle θ over time τ, the error in the transported ground projection is at most |θ|/(ωτ). Excitation from the ground state has probability at most its square. Both estimates are uniform in the scaled time. The exact solution also gives a case where a longer run has greater final error.

This is an explicit two-level specialization of the rates in Theorem 1. Assume ω, τ and ℏ are positive and use the rotation about X of the Z Hamiltonian. The sharp maximum and the nonmonotone example follow from the exact solution.

[S. Jansen, M.-B. Ruskai and R. Seiler, ptl(317).pdf](https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28317%29.pdf) · [arXiv quant-ph/0603175v3](https://arxiv.org/abs/quant-ph/0603175v3) · [PDF page 3](https://arxiv.org/pdf/quant-ph/0603175v3#page=3) · [PDF page 4](https://arxiv.org/pdf/quant-ph/0603175v3#page=4)

`QM.Adiabatic.instantaneous_spectrum`, `QM.Adiabatic.spectral_gap`, `QM.Adiabatic.rotating_spin`, `QM.Adiabatic.transition_exact`, `QM.Adiabatic.uniform_projection_isBigO`, `QM.Adiabatic.uniform_excitation_isBigO`, `QM.Adiabatic.worstCase_limit`, `QM.Adiabatic.finalError_not_antitone`

### spin.transitionless · parallel transport

Adding iℏ[P′(s),P(s)]/τ to the instantaneous Hamiltonian transports the ground subspace exactly at any positive runtime. In this rotating frame the correction is a Pauli X term.

Equation (7) uses ℏ = 1. P′ is the derivative with respect to the fixed path parameter s. The algebra of differentiable projections is general. The constructed propagator and transition probability concern the rotating spin.

[S. Jansen, M.-B. Ruskai and R. Seiler, ptl(317).pdf](https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28317%29.pdf) · [arXiv quant-ph/0603175v3](https://arxiv.org/abs/quant-ph/0603175v3) · [PDF page 5](https://arxiv.org/pdf/quant-ph/0603175v3#page=5)

`QM.Adiabatic.projection_off_diagonal`, `QM.Adiabatic.connection_unique`, `QM.Adiabatic.connection_ground`, `QM.Adiabatic.parallel_hasDerivAt`, `QM.Adiabatic.correction_eq`, `QM.Adiabatic.assisted_scaled`, `QM.Adiabatic.assisted_intertwines`, `QM.Adiabatic.transitionless`

### spin.holonomy · geometric phase

The horizontal lift of one great-circle turn ends at the negative of its initial ket. The dynamical-phase-compensated state approaches this lift as the runtime grows. Interference against a reference arm converts that relative sign into a change of output port.

Use a ground state of unit norm, an X rotation through 2π and an ideal balanced recombination. The textbook gives the spinor rotation convention. The horizontal lift, limit and output probabilities are further deductions.

[QuadriviumPress, ch-04-time-evolution.md, lines 539–565](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L539-L565)

`QM.Adiabatic.existsUnique_horizontal`, `QM.Adiabatic.berry_holonomy`, `QM.Adiabatic.horizontal_double_cycle`, `QM.Adiabatic.compensated_error`, `QM.Adiabatic.berry_limit`, `QM.Adiabatic.ports_normalized`, `QM.Adiabatic.adiabatic_interference`

## Wave

### wave.evolution · specialization

The free propagator multiplies each Fourier amplitude by exp(−itp²/(2mℏ)) before the inverse transform.

Take a square-integrable state on the line, positive mass and ℏ. The source uses angular wave number. Lean uses cyclic frequency k with p = 2πℏk.

[M. J. Madsen and D. E. Krause, part2.tex, lines 2409–2446](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part2.tex#L2409-L2446)

`QM.Wave.FreeParticle.frequencyFlow_ae`, `QM.Wave.FreeParticle.propagator_apply`, `QM.Wave.FreeParticle.propagator_add`, `QM.Wave.FreeParticle.propagator_continuous`

### wave.momentum · prediction

Free evolution conserves the momentum distribution. A packet flat on the positive frequency band [0,K] then retains probability 1/2 in its lower half.

For the half-band prediction K is positive and the initial Fourier amplitude is normalized and zero outside [0,K].

[M. J. Madsen and D. E. Krause, part3.tex, lines 651–652](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part3.tex#L651-L652)

`QM.Wave.FreeParticle.measureMomentum_propagator`, `QM.Wave.FreeParticle.packet_interval`, `QM.Wave.FreeParticle.packet_lower_half`, `QM.Wave.FreeParticle.momentum_measure`, `QM.Wave.FreeParticle.momentum_event`, `QM.Wave.FreeParticle.momentum_evolve`

### wave.events · specialization

Momentum windows are orthogonal projections, countably additive on each state. Their squared projected norm gives the mass of the event.

Use the pure-state specialization of the projection probability rule on the line, with measurable events and pairwise disjointness for additivity.

[Simon Rea, notes on lectures by Frederic P. Schuller, 01axioms.tex, lines 318–329](https://github.com/sreahw/schuller-quantum/blob/aabdd400ec8a90d1071c04da388f1e68e5b7053e/qt/01axioms.tex#L318-L329)

`QM.Wave.FreeParticle.momentumProjection_isStarProjection`, `QM.Wave.FreeParticle.momentumProjection_hasSum`, `QM.Wave.FreeParticle.momentumProjection_norm_sq`, `QM.Wave.FreeParticle.packet_projection_lower_half`

### wave.well · consequence

The normalized sine modes vanish at both walls, form an orthonormal basis and satisfy the differential equation. The energies π²ℏ²(n+1)²/(2mL²) exhaust the eigenvalues, each of multiplicity one. These levels form the entire spectrum.

Use the mode-defined infinite well on an interval of length L with positive mass and ℏ. Lean starts at n = 0. The operator domain requires square-summable energy-weighted coefficients.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 84–116](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L84-L116)

`QM.Wave.Well.wall_left`, `QM.Wave.Well.wall_right`, `QM.Wave.Well.orthonormal`, `QM.Wave.Well.complete`, `QM.Wave.Well.differential_mode`, `QM.Wave.Well.energy_formula`, `QM.Wave.Well.domain_iff`, `QM.Wave.Well.eigenvalue_iff`, `QM.Wave.Well.eigenspace_simple`, `QM.Wave.Well.ground_energy_bound`, `QM.Wave.Well.spectrum`, `QM.Wave.Well.graph_iff_differential_pair`, `QM.Wave.Well.domain_iff_differential_pair`

### wave.oscillator · consequence

The one-dimensional oscillator has simple energy eigenvalues ℏω(n+1/2), equally spaced by ℏω. A normalized domain vector has expected energy at least ℏω/2. These levels form the entire spectrum.

Use positive mass, ℏ and frequency, with the Hamiltonian defined by its complete orthonormal system of modes. The differential expression is checked on the modes and finite linear combinations.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 562–634](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L562-L634)

`QM.Wave.Oscillator.reference_complete`, `QM.Wave.Oscillator.differential_mode`, `QM.Wave.Oscillator.core_differential`, `QM.Wave.Oscillator.energy_gap`, `QM.Wave.Oscillator.domain_iff`, `QM.Wave.Oscillator.eigenvalue_iff`, `QM.Wave.Oscillator.eigenspace_simple`, `QM.Wave.Oscillator.zero_point_bound`, `QM.Wave.Oscillator.spectrum`

### wave.robertson · consequence

The variance product dominates the squared covariance plus the squared imaginary part of the inner product of the two operator images.

Use two symmetric operators and a normalized vector in both domains. This strengthened form avoids assuming the two operator products are defined.

[QuadriviumPress, ch-03-operators-measurement.md, lines 581–588](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L581-L588)

`QM.Wave.robertson_schrodinger`

### wave.heisenberg · consequence

Position and momentum satisfy XP − PX = iℏI on Schwartz functions. For a normalized such function the standard deviations obey ΔX ΔP ≥ ℏ/2.

Use the real line with momentum −iℏ times the spatial derivative and positive ℏ. The Schwartz hypothesis ensures both products exist.

[M. J. Madsen and D. E. Krause, part2.tex, lines 2312–2350](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part2.tex#L2312-L2350)

`QM.Wave.FreeParticle.canonical_commutation`, `QM.Wave.FreeParticle.schwartz_uncertainty`, `QM.Wave.FreeParticle.heisenberg`

### wave.position · consequence

Restriction to a measurable detector region is an orthogonal projection. Expanding centered windows converge strongly to the identity while the operator-norm gap stays at least one.

Work in L² on the real line with Lebesgue measure. For countable additivity take disjoint measurable windows. Interpret squared norms on unit states as detector probabilities.

[QuadriviumPress, ch-06-position-momentum.md, lines 671–687](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L671-L687)

`QM.Wave.window_projection`, `QM.Wave.window_norm_sq`, `QM.Wave.window_hasSum`, `QM.Wave.centeredWindow_strong`, `QM.Wave.centeredWindow_gap`, `QM.Wave.centeredWindow_not_norm`, `QM.Wave.position_measure`, `QM.Wave.position_event`

### wave.kinetic · specialization

The free Hamiltonian equals the square of the momentum operator divided by twice the mass, with the same operator domain. On Schwartz functions this is −ℏ²/(2m) times the second derivative.

Work on the line with positive mass and ℏ. Membership in the domain of P² requires both ψ and Pψ to be in the domain of P.

[QuadriviumPress, ch-06-position-momentum.md, lines 699–709](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L699-L709)

`QM.Wave.FreeParticle.mem_hamiltonian_iff_momentum_sq`, `QM.Wave.FreeParticle.hamiltonian_eq_momentum_sq`, `QM.Wave.FreeParticle.kinetic_schwartz`, `QM.Wave.FreeParticle.hamiltonian_measure`, `QM.Wave.FreeParticle.hamiltonian_event`, `QM.Wave.FreeParticle.hamiltonian_evolve`

### wave.moments · prediction

For a flat packet with momentum from 0 to pₘₐₓ, the mean momentum is pₘₐₓ/2, its variance is pₘₐₓ²/12 and the mean energy is pₘₐₓ²/(6m).

Use free evolution of a normalized state with constant amplitude on the cyclic frequency band [0,K] and zero elsewhere. Take K positive and pₘₐₓ = 2πℏK.

[QuadriviumPress, ch-06-position-momentum.md, lines 699–709](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L699-L709)

`QM.Wave.FreeParticle.packet_mean_momentum`, `QM.Wave.FreeParticle.packet_mean_energy`, `QM.Wave.FreeParticle.packet_momentum_variance`

### wave.sinc · prediction

The initial position density of the normalized flat-band state is K sinc²(πKx). Its position second moment diverges, so the packet lies outside the position operator domain.

Apply the Fourier dual of the slit calculation, exchanging position and frequency. The interval [0,K] adds a phase relative to a centered band. Take K positive and sinc(u) = sin(u)/u with value one at zero.

[M. J. Madsen and D. E. Krause, part3.tex, lines 96–110](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part3.tex#L96-L110)

`QM.Wave.fourierInv_band`, `QM.Wave.packet_position`, `QM.Wave.packet_not_mem_position`, `QM.Wave.packet_position_not_memLp`, `QM.Wave.born_second_moment_iff`, `QM.Wave.packet_position_second_moment`

### wave.position_spectrum · consequence

The position operator has continuous spectrum equal to the real line and has no eigenvalues.

Use multiplication by position on its maximal domain in L² of the line with Lebesgue measure.

[QuadriviumPress, ch-06-position-momentum.md, lines 99–107](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L99-L107)

`QM.Wave.position_spectrum`, `QM.Wave.position_no_eigenvalues`, `QM.Wave.position_continuousSpectrum`

### wave.momentum_spectrum · consequence

Momentum has continuous spectrum equal to the real line. Plane waves provide no normalized eigenvectors.

Use the Fourier realization of momentum in L² of the line with ℏ positive.

[QuadriviumPress, ch-06-position-momentum.md, lines 471–476](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L471-L476)

`QM.Wave.FreeParticle.momentum_spectrum`, `QM.Wave.FreeParticle.momentum_no_eigenvalues`, `QM.Wave.FreeParticle.momentum_continuousSpectrum`

### wave.energy_spectrum · consequence

The free Hamiltonian has continuous spectrum [0,∞) and has no eigenvalues, even at the threshold zero.

Use the maximal kinetic-energy operator for positive mass and ℏ in L² of the line. The momentum components in the source are generalized states.

[QuadriviumPress, ch-06-position-momentum.md, lines 699–709](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L699-L709)

`QM.Wave.FreeParticle.hamiltonian_spectrum`, `QM.Wave.FreeParticle.hamiltonian_no_eigenvalues`, `QM.Wave.FreeParticle.hamiltonian_continuousSpectrum`

### wave.weyl · canonical commutation

On the line the displacement operators compose with phase exp(i(pb−qa)/(2ℏ)) for shifts (a,p) and (b,q). Free motion carries (a,p) to (a+tp/m,p). A closed translation and kick loop has relative phase pa/ℏ and exchanges the two interference ports at pa = πℏ.

Take positive mass and ℏ. Translations act by ψ(x−a) and boosts by exp(ipx/ℏ). The interference consequence assumes two coherently combined equal-amplitude branches and a normalized input.

[R. F. Werner, quant-ph-9504016.tex, lines 753–772](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-9504016/quant-ph-9504016.tex#L753-L772) · [arXiv quant-ph/9504016](https://arxiv.org/abs/quant-ph/9504016)

`QM.Wave.FreeParticle.weyl`, `QM.Wave.FreeParticle.displacement_mul`, `QM.Wave.FreeParticle.displacement_jointly_continuous`, `QM.Wave.FreeParticle.fourier_displacement`, `QM.Wave.FreeParticle.propagator_displacement`, `QM.Wave.FreeParticle.moving_position_event`, `QM.Wave.FreeParticle.loop_bright`, `QM.Wave.FreeParticle.loop_dark`, `QM.Wave.FreeParticle.loop_total`, `QM.Wave.FreeParticle.loop_switch`

### wave.extended_uncertainty · extension

The product of the position and momentum variances is at least (ℏ/2)² for every normalized L² wavefunction on the line. The infimum over centers of the second moment defines each variance, including infinite values. Gaussians attain equality.

The weak commutation relation holds on the intersection of the two operator domains. The Born-measure extension handles a divergent variance using the absence of eigenvectors for the conjugate observable.

[M. J. Madsen and D. E. Krause, part2.tex, lines 2312–2350](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part2.tex#L2312-L2350)

`QM.Wave.FreeParticle.weak_canonical_commutation`, `QM.Wave.FreeParticle.heisenberg_full`, `QM.Wave.FreeParticle.heisenberg_born`, `QM.Wave.FreeParticle.heisenberg_variance`, `QM.Wave.FreeParticle.gaussian_heisenberg_variance`

### wave.dirichlet · operator domain

The Hamiltonian of the infinite well acts almost everywhere as −ℏ²/(2m) times the second derivative. Its domain consists exactly of states with a continuously differentiable representative vanishing at both ends, absolutely continuous first derivative and square-integrable second derivative.

The textbook supplies the stationary equation and hard walls. This domain characterization concerns the self-adjoint realization on L² of a finite interval of positive length. No point values are assigned to a general L² class.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 84–116](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L84-L116)

`QM.Wave.Well.representative_regular`, `QM.Wave.Well.hamiltonian_differential_ae`, `QM.Wave.Well.graph_iff_regular`, `QM.Wave.Well.domain_iff_regular`

### wave.well_revival · full and fractional revivals

In the well of length L, T = 4mL²/(πℏ) gives exact return, T/2 gives the negative of the reflected wave, and T/4 gives a coherent sum of the original wave and its reflection. A normalized state initially supported in the left half is found there at T/4 with probability 1/2.

The source exercises concern superposition, symmetry and time dependence. These deductions use the quadratic spectrum for arbitrary L² states. The general quarter-period detector formula keeps the interference term.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 712–733](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L712-L733)

`QM.Wave.Well.half_revival`, `QM.Wave.Well.revival`, `QM.Wave.Well.half_revival_position`, `QM.Wave.Well.quarter_revival`, `QM.Wave.Well.quarter_density`, `QM.Wave.Well.quarter_event`, `QM.Wave.Well.quarter_left_half`

## Bell

### bell.entanglement · consequence

The normalized sum of the 00 and 11 basis vectors cannot factor into two one-spin vectors.

Use the standard product basis of two complex two-dimensional spaces.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 230–258](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L230-L258)

`QM.Bell.phi_entangled`

### bell.marginals · specialization

Summing over outcomes of a complete remote measurement preserves either local marginal.

Use a two-qubit vector and a finite remote family summing to the identity. Probabilities require effects and a unit vector.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 495–533](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L495-L533)

`QM.Bell.no_signalling_to_alice`, `QM.Bell.no_signalling_to_bob`

### bell.local · consequence

The absolute CHSH score of a local model with a common source distribution is at most two.

Responses are measurable, bounded by one in magnitude and factor at each source value. All four experiments use the same probability measure.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 570–612](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L570-L612)

`QM.Bell.classical_pointwise`, `QM.Bell.classical_bound_finite`, `QM.Bell.classical_bound`

### bell.quantum · specialization

The absolute CHSH score is bounded by 2√2. A Bell pair with the stated coplanar analyzers attains the bound and excludes the local models.

Use a unit vector and bounded self-adjoint involutions. Use real parts for products of operators. For the example take Φ⁺, settings Z and X on the first spin, and (Z ± X)/√2 on the second.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 625–657](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L625-L657)

`QM.Bell.tsirelson_bound`, `QM.Bell.quantum_bound`, `QM.Bell.chsh_exact`, `QM.Bell.chsh_from_joint`, `QM.Bell.chsh_violation`, `QM.Bell.chsh_optimal`, `QM.Bell.no_local_model`

### bell.singlet · prediction

The singlet CHSH score is −2√2.

Use coplanar settings at angles 0°, 90°, 45° and −45°, with a negative sign on the fourth correlation.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 1226–1230](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L1226-L1230)

`QM.Bell.singlet_correlation`, `QM.Bell.singlet_chsh`

### bell.pr · consequence

The Popescu–Rohrlich distribution has fair marginals and CHSH score four. A quantum model with dichotomic observables cannot reproduce it.

Use two binary settings and outcomes per station. The quantum model uses a unit vector and bounded self-adjoint involutions.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 659–668](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L659-L668)

`QM.Bell.pr_nonneg`, `QM.Bell.pr_normalized`, `QM.Bell.pr_alice_marginal`, `QM.Bell.pr_bob_marginal`, `QM.Bell.pr_chsh`, `QM.Bell.pr_no_quantum`

### bell.chsh_bounds · bound

Equations (1) and (2) bound the CHSH score E₀₀ + E₀₁ + E₁₀ − E₁₁ by 2 for local correlations and by 2√2 for quantum correlations. The Lean bounds also control its absolute value. A two-qubit experiment attains 2√2.

The local model uses a common probability distribution and factorized conditional correlations with each response in [−1,1]. The quantum bound uses a unit vector and self-adjoint involutions, taking the real part of each product expectation.

[Laurell et al., 2405.10899.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2405.10899.html) · [arXiv 2405.10899v1](https://arxiv.org/abs/2405.10899v1) · [#A1.EGx1](https://arxiv.org/html/2405.10899v1#A1.EGx1) · [#A1.EGx2](https://arxiv.org/html/2405.10899v1#A1.EGx2)

`QM.Bell.classical_bound`, `QM.Bell.tsirelson_bound`, `QM.Bell.chsh_exact`

### bell.tradeoff · joint bound

For the same correlation table, let S = E₁₁ + E₁₂ + E₂₁ − E₂₂ and S′ = −E₁₁ + E₁₂ + E₂₁ + E₂₂. The sum S² + S′² is at most 8. Thus |S| = 2√2 forces S′ = 0. The explicit two-spin experiment lies on this boundary.

Equations (5) and (A1)–(A5) use the two choices of CHSH signs. The Lean proof bounds real product expectations for any four self-adjoint involutions and every normalized state vector, with no dimension restriction.

[B. G. Christensen et al., 1506.01649.pdf](https://github.com/KwiatLab/group-website-jekyll/blob/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/Exploring%20the%20Limits%20of%20Quantum%20Nonlocality%20with%20Entangled%20Photons.pdf) · [arXiv 1506.01649](https://arxiv.org/abs/1506.01649) · [DOI 10.1103/PhysRevX.5.041052](https://doi.org/10.1103/PhysRevX.5.041052) · [PDF page 3](https://raw.githubusercontent.com/KwiatLab/group-website-jekyll/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/Exploring%20the%20Limits%20of%20Quantum%20Nonlocality%20with%20Entangled%20Photons.pdf#page=3) · [PDF page 7](https://raw.githubusercontent.com/KwiatLab/group-website-jekyll/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/Exploring%20the%20Limits%20of%20Quantum%20Nonlocality%20with%20Entangled%20Photons.pdf#page=7)

`QM.Bell.score_squares`, `QM.Bell.vector_tradeoff`, `QM.Bell.tradeoff`, `QM.Bell.equality_alternate_zero`, `QM.Bell.experiment_boundary`

### bell.rigidity · equality criterion

At S = 2√2 the action of Alice’s two settings on the state is given by the normalized sum and difference of Bob’s actions. If settings at different sites commute, each party’s own two settings anticommute on that state.

This is a consequence of the sum-of-squares proof for the positive extremum of (A1). No operator identity on the whole Hilbert space or uniqueness of the global state is inferred.

[B. G. Christensen et al., 1506.01649.pdf](https://github.com/KwiatLab/group-website-jekyll/blob/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/Exploring%20the%20Limits%20of%20Quantum%20Nonlocality%20with%20Entangled%20Photons.pdf) · [arXiv 1506.01649](https://arxiv.org/abs/1506.01649) · [DOI 10.1103/PhysRevX.5.041052](https://doi.org/10.1103/PhysRevX.5.041052) · [PDF page 7](https://raw.githubusercontent.com/KwiatLab/group-website-jekyll/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/Exploring%20the%20Limits%20of%20Quantum%20Nonlocality%20with%20Entangled%20Photons.pdf#page=7)

`QM.Bell.maximal_vectors`, `QM.Bell.equality_actions`, `QM.Bell.equality_anticommutes_left`, `QM.Bell.equality_anticommutes_right`

### bell.turin · Classical CHSH bound

The average CHSH combination of four binary correlations has absolute value at most two for local response functions. Lean also computes a quantum value of 2√2.

Exchange the two settings of Alice to move the minus sign from AB′ to A′B′. The bound holds for a shared probability space and bounded local responses. The quantum calculation uses the independently defined Bell experiment, avoiding the inconsistent sine squares on line 67.

[P. Rocchietti March, lez25_260521.tex, lines 58–61](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/LT_courses/mq2/latex_source/lessons/lez25_260521.tex#L58-L61)

`QM.Bell.classical_pointwise`, `QM.Bell.classical_bound`, `QM.Bell.chsh_exact`, `QM.Bell.chsh_violation`

## Measurement

### measurement.phase · consequence

A global phase leaves every projective weight unchanged.

Multiply the entire ket by a scalar of modulus one.

[QuadriviumPress, ch-02-states-amplitudes.md, lines 613–627](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-02-states-amplitudes.md#L613-L627)

`QM.Spin.prob_phase`, `QM.Projective.weight_phase`

### measurement.ray · postulate

Pure vector states are determined by their rays. Dividing an effect expectation by the squared norm removes the scale of the ket.

Use nonzero vectors in a complex Hilbert space and effects between zero and the identity.

[Gabriele Carcassi, Lorenzo Maccone, Christine A. Aidala, QuantumComposition.tex, lines 544–565](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2019-QuantumComposition/Source/QuantumComposition.tex#L544-L565) · [arXiv 2003.11007](https://arxiv.org/abs/2003.11007)

`QM.Measurement.ray`, `QM.Measurement.ray_eq_iff`, `QM.Measurement.born_ray`

### measurement.density · consequence

The density operator of a unit vector gives the same probabilities as its ray. A random mixture of preparations mixes detector probabilities with the same weights.

The pure density operator is rank one. The mixing weight lies in the unit interval.

[QuadriviumPress, ch-03-operators-measurement.md, lines 905–936](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L905-L936)

`QM.Measurement.ketDensity`, `QM.Measurement.ketDensity_toState`, `QM.Measurement.born_ketDensity`, `QM.Measurement.density_projection`, `QM.Measurement.born_mix`

### measurement.povm · postulate

A measurement supplies a probability law. The probability of a measurable outcome set equals the real trace of the density operator times its event effect.

Use a positive trace-class operator of trace one and a normalized POVM. The event formulation requires no density with respect to Lebesgue measure.

[Jesús Rubio, chapter2.tex, lines 103–117](https://github.com/rubiojimenez/nonasymptotic-quantum-metrology/blob/f1fc8318396866fdfd2a1341cbf63e82e07c9074/thesis/chapters/chapter2.tex#L103-L117) · [arXiv 1912.02324](https://arxiv.org/abs/1912.02324)

`QM.Measurement.born_mem`, `QM.Measurement.born_density`, `QM.Measurement.law`, `QM.Measurement.law_event`, `QM.Measurement.law_ket`

### measurement.sharp · specialization

For projective measurements the probability of an event in a pure state equals the squared norm of its projection.

The state vector is normalized and each event effect is an orthogonal projection.

[Simon Rea, notes on lectures by Frederic P. Schuller, 01axioms.tex, lines 318–325](https://github.com/sreahw/schuller-quantum/blob/aabdd400ec8a90d1071c04da388f1e68e5b7053e/qt/01axioms.tex#L318-L325)

`QM.Measurement.sharp_iff`, `QM.Measurement.born_projection`, `QM.Measurement.law_projective`

### measurement.conditional · specialization

For successive projective tests the joint weight factors through a conditional probability on a positive first branch. Commuting tests have symmetric joint weights and an unread first test preserves the second marginal.

Use normalized pure inputs and ideal projective updates. Zero-weight branches have zero joint weight. The ordered product identity also applies without commutation.

[Jesús Rubio, chapter2.tex, lines 126–137](https://github.com/rubiojimenez/nonasymptotic-quantum-metrology/blob/f1fc8318396866fdfd2a1341cbf63e82e07c9074/thesis/chapters/chapter2.tex#L126-L137) · [arXiv 1912.02324](https://arxiv.org/abs/1912.02324)

`QM.Projective.conditional`, `QM.Projective.product_rule`, `QM.Projective.impossible_branch`, `QM.Projective.joint_symmetric`, `QM.Projective.nondisturbance`, `QM.Projective.Family.total_probability`

### measurement.lueders · exercise

For an unread ideal measurement of A, the probabilities for all outcomes of B remain unchanged in every density operator exactly when A and B commute. For one sharp second event, testing certainty on its range already suffices.

Use finite families of orthogonal projections resolving the identity, with distinct numerical labels within each family. The event spaces may be degenerate. The density operators are trace class. The all-state quantifier is essential.

[Casini and Huerta, reformatted TeX, lectures1.tex, line 1442](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/2201.13310/lectures1.tex#L1442-L1442) · [arXiv 2201.13310](https://arxiv.org/abs/2201.13310)

`QM.Projective.Family.loss`, `QM.Projective.Family.preserves_certainty_iff`, `QM.Projective.Family.disturbance_witness`, `QM.Projective.Family.nondisturbance_iff`, `QM.Projective.Family.pinch_twice`, `QM.Projective.Family.pinch_expectation`, `QM.Projective.Family.commute_iff`, `QM.Projective.Family.lueders`, `QM.Instrument.branch_born`, `QM.Instrument.dual`, `QM.Instrument.trace_preserving`, `QM.Instrument.unread_twice`, `QM.Instrument.lueders`, `QM.Instrument.lueders_probabilities`

### measurement.unread · prediction

An unread Z measurement makes the following positive Y probability one half. This disturbance rules out commutation of the negative Z and positive Y tests.

Start with any normalized two-component spinor. Sum both ideal Z branches. The source illustrates the corresponding X test.

[QuadriviumPress, ch-03-operators-measurement.md, lines 987–1019](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L987-L1019)

`QM.Experiment.y_after_unread_z`, `QM.Experiment.incompatible`

### measurement.observable · consequence

An exhaustive finite family of pairwise orthogonal projectors defines normalized event probabilities and a self-adjoint observable with prescribed real values.

Use a unit ket. Each projector acts on the eigenspace with the assigned value. A different outcome cannot follow immediately after a selected positive branch.

[Vincent Russo, preliminaries.tex, lines 499–506](https://github.com/vprusso/phd_thesis/blob/d68b221c1db61ffb146c18d3027681ee0eb0fe29/thesis/preliminaries.tex#L499-L506) · [arXiv 1704.07375](https://arxiv.org/abs/1704.07375)

`QM.Projective.Family.normalized`, `QM.Projective.Family.exclusive`, `QM.Projective.Family.observable`, `QM.Projective.Family.selfAdjoint_observable`, `QM.Projective.Family.spectral_action`

### measurement.mean · consequence

The Born-weighted average of the recorded values is the expectation of the observable.

Use a normalized vector and a finite projective measurement with real labels.

[QuadriviumPress, ch-03-operators-measurement.md, lines 364–379](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L364-L379)

`QM.Projective.Family.first_moment`

### measurement.variance · consequence

The variance is nonnegative and equals the second moment minus the square of the first moment.

Use a normalized vector and a finite projective measurement with real labels.

[QuadriviumPress, ch-03-operators-measurement.md, lines 451–462](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L451-L462)

`QM.Projective.Family.second_moment`, `QM.Projective.Family.variance_nonneg`, `QM.Projective.Family.variance_eq`

### measurement.trace_probability · postulate

For a measurement effect A, the outcome probability in a density state ρ is Tr(ρA). A normalized pure state ψ gives ⟨ψ,Aψ⟩.

Take a positive trace-class operator of trace one and a bounded effect between zero and the identity. Lean reads the real part. This entry uses only the probability formulas in the cited discussion of operationalism.

[Wallace, reformatted TeX, 0712.0149.tex, lines 539–541](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0712.0149/0712.0149.tex#L539-L541) · [arXiv 0712.0149](https://arxiv.org/abs/0712.0149)

`QM.Measurement.born_density`, `QM.Measurement.born_ketDensity`, `QM.Measurement.law_event`, `QM.Measurement.law_ket`

### measurement.povm_pairing · definition

A finite POVM consists of positive effects Aₐ summing to the identity. The probability assigned by state ω to outcome a is ω(Aₐ) and lies in [0,1].

Use normalized states and effects bounded above by the identity. A finite-dimensional density matrix gives the same probability by the trace rule.

[Miyadera and Imai, reformatted TeX, heiserevtex4prep3.tex, lines 230–243](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0809.1714/heiserevtex4prep3.tex#L230-L243) · [arXiv 0809.1714](https://arxiv.org/abs/0809.1714)

`QM.Measurement.born`, `QM.Measurement.born_mem`, `QM.Composite.born`

### measurement.joint · specialization

For two finite POVMs with pairwise commuting effects, the products form a joint POVM with the original probability distributions as marginals.

Use a finite-dimensional complex system and arbitrary density matrices. The converse in the Lean development assumes a sharp first observable.

[Miyadera and Imai, reformatted TeX, heiserevtex4prep3.tex, lines 244–252](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0809.1714/heiserevtex4prep3.tex#L244-L252) · [arXiv 0809.1714](https://arxiv.org/abs/0809.1714)

`QM.Joint.product`, `QM.Joint.product_marginals`, `QM.Joint.Marginals.born`, `QM.Joint.jointly_measurable_iff`

### measurement.union_bound · sequential bound

Lemma 15 states Gao’s union bound. If each of T tests signals with probability at most ε on the initial state, the probability of any signal in sequence is at most 4Tε. The formal proof also bounds it by four times the sum of the individual initial probabilities.

The list contains binary orthogonal projections in execution order. Only the negative outcome continues, by the Lüders rule. No independence or pairwise commutation is assumed. The state-functional proof includes mixed states in arbitrary Hilbert dimension.

[Harrow, Lin and Montanaro, ptl(200).pdf](https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28200%29.pdf) · [arXiv 1607.03236v3](https://arxiv.org/abs/1607.03236v3) · [PDF page 16](https://arxiv.org/pdf/1607.03236v3#page=16)

`QM.Sequential.detect_cons`, `QM.Sequential.gentle`, `QM.Sequential.detection_and_disturbance`, `QM.Sequential.union_bound`, `QM.Sequential.response_le`, `QM.Sequential.union_bound_state`, `QM.Sequential.union_bound_mixed`, `QM.Sequential.survivor_probability`

### measurement.naimark · projection dilation

The positive square roots of a finite POVM define an isometry into a direct sum. Compression of each sharp coordinate projection gives the original effect. Every event has the same Born probability for both pure and mixed inputs.

The input Hilbert space may be infinite-dimensional. Outcomes form a finite set with measurable singletons. Trace duality transports density operators between spaces.

[T. Heinosaari, T. Miyadera and M. Ziman, quincomp.tex, lines 1651–1663](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1511.07548/quincomp.tex#L1651-L1663) · [arXiv 1511.07548](https://arxiv.org/abs/1511.07548)

`QM.Dilation.test_projection`, `QM.Dilation.test_orthogonal`, `QM.Dilation.test_complete`, `QM.Dilation.stack_gram`, `QM.Dilation.Observable.compressed`, `QM.Dilation.Observable.encode_isometry`, `QM.Dilation.push_dual`, `QM.Dilation.push_trace_of_isometry`, `QM.Dilation.event_compression`, `QM.Dilation.pointer_law`, `QM.Dilation.pointer_law_ket`

### measurement.shared_pointer · joint measurement

A joint matrix POVM realizes both marginals as compressions of sums of projections of one sharp pointer.

Assume a finite parent POVM with the stated marginals. This constructs a simultaneous dilation for that parent.

[T. Heinosaari, T. Miyadera and M. Ziman, quincomp.tex, lines 805–817](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1511.07548/quincomp.tex#L805-L817) · [arXiv 1511.07548](https://arxiv.org/abs/1511.07548)

`QM.Dilation.dilated_marginals`

### measurement.minimal · minimality

Restricting a realization to the closed span of its projected preparations yields a minimal realization with identical compressed events.

The source states the closed-span condition. The proof restricts a finite-outcome measurement on an arbitrary complex Hilbert space.

[B. V. R. Bhat, A. Chongdar and Sruthymurali, 2509.11785.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2509.11785.html) · [arXiv 2509.11785v2](https://arxiv.org/abs/2509.11785v2) · [#S2.Thmdfn25.p1, passage 2](https://arxiv.org/html/2509.11785v2#S2.Thmdfn25.p1) · [#S2.Ex20](https://arxiv.org/html/2509.11785v2#S2.Ex20)

`QM.Dilation.Realization.carrier_eq`, `QM.Dilation.Realization.invariant`, `QM.Dilation.Realization.reduced_minimal`, `QM.Dilation.minimal_naimark`

### measurement.unitary_pointer · unitary measurement model

A self-adjoint unitary coupling with a separate ready slot implements a sharp pointer measurement. Each output slot contains the corresponding square-root amplitude.

The reference discusses an enlarged system. The explicit reflection uses orthogonal preparation and record subspaces and requires a finite family of effects summing to the identity.

[A. Peres, quant-ph-9906023-charter.tex, lines 791–813](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-9906023/quant-ph-9906023-charter.tex#L791-L813) · [arXiv quant-ph/9906023](https://arxiv.org/abs/quant-ph/9906023)

`QM.Dilation.Observable.coupling_unitary`, `QM.Dilation.Observable.coupling_ready`, `QM.Dilation.Observable.empty_port`, `QM.Dilation.Observable.kraus_port`, `QM.Dilation.Observable.coupling_probability`, `QM.Dilation.physical_measurement`

### measurement.pointer_update · instrument implementation

Reading the surviving coordinate after the sharp pointer projection yields the exact unnormalized branch √Eᵢ ρ √Eᵢ. Summing all branches preserves trace.

The reference gives a general Kraus update. This construction chooses one positive Kraus operator per outcome. Conditional states require nonzero branch probability.

[B. C. Stacey, 1412.2409.tex, lines 828–851](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1412.2409/1412.2409.tex#L828-L851) · [arXiv 1412.2409](https://arxiv.org/abs/1412.2409)

`QM.Dilation.Observable.implemented`, `QM.Dilation.Observable.branch_trace`, `QM.Dilation.Observable.branch_born`, `QM.Dilation.Observable.branch_zero_iff`, `QM.Dilation.Observable.joint_rule`, `QM.Dilation.Observable.trace_preserving`, `QM.Dilation.Observable.unread_projective`

## Evolution

### evolution.bounded · consequence

The exponential of −itH/ℏ solves the Schrödinger equation uniquely and preserves inner products.

Take ℏ positive and H bounded, time independent and self-adjoint on a complex Hilbert space.

[QuadriviumPress, ch-04-time-evolution.md, lines 90–133](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L90-L133)

`QM.Bounded.evolve_solves`, `QM.Bounded.schrodinger`, `QM.Bounded.existsUnique_solution`, `QM.Bounded.unitary_evolve`, `QM.Bounded.norm_evolve`, `QM.Bounded.inner_evolve`

### evolution.conserved · consequence

The Schrödinger and Heisenberg pictures agree on expectations. A commuting observable is constant in the Heisenberg picture, so the expected energy is conserved.

Take ℏ positive, H bounded, time independent and self-adjoint, and an observable with no explicit time dependence. The conservation assertion requires commutation with H.

[QuadriviumPress, ch-04-time-evolution.md, lines 725–736](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L725-L736)

`QM.Bounded.pictures_agree`, `QM.Bounded.conserved`, `QM.Bounded.energy_conserved`

### evolution.ehrenfest · equation of motion

Differentiating the Heisenberg operator in norm gives the time-evolved (i/ℏ)[H,B]. Differentiating its expectation yields the same commutator in the evolving state. Conservation in every unit state implies commutation, and for self-adjoint B this characterizes a symmetry of H.

H is bounded, self-adjoint and time independent. B is bounded and independent of time. Only the symmetry generated by B needs its self-adjointness.

[QuadriviumPress, ch-04-time-evolution.md, lines 725–736](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L725-L736)

`QM.Bounded.rate_eq`, `QM.Bounded.heisenberg_equation`, `QM.Bounded.ehrenfest`, `QM.Bounded.conserved_iff`, `QM.Bounded.expectation_conserved_iff`, `QM.Bounded.symmetry_iff_conservation`

### evolution.rate · observable speed

Equation (1) bounds the rate of change of a mean by 2ΔB ΔH in units with ℏ = 1. Keeping ℏ explicit gives ℏ |d⟨B⟩/dt| ≤ 2ΔB ΔH. For a projection of probability p, ΔB² = p(1 − p).

Use a normalized pure state and a bounded self-adjoint observable. The operator-exponential result uses a bounded autonomous Hamiltonian. The geometric estimate needs only a differentiable unit curve.

[Miao et al., 2510.05794.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2510.05794.html) · [arXiv 2510.05794v1](https://arxiv.org/abs/2510.05794v1) · [#S2.p2](https://arxiv.org/html/2510.05794v1#S2.p2) · [#S7.EGx1](https://arxiv.org/html/2510.05794v1#S7.EGx1)

`QM.SpeedLimit.projection_variance`, `QM.SpeedLimit.instantaneous`, `QM.SpeedLimit.observable_derivative`, `QM.SpeedLimit.observable_rate`, `QM.Bounded.centered_velocity`, `QM.Bounded.observable_speed`

### evolution.speed_limit · integrated bound

For autonomous unitary dynamics the angle arccos |⟨ψ(s),ψ(t)⟩| is at most ΔH |t−s|/ℏ. Consequently orthogonality requires ΔH |t−s| ≥ πℏ/2. A transverse spin with initial positive Z saturates the bound up to its first flip.

This formalizes the closed-system bound discussed in the introduction. For an unbounded self-adjoint generator the initial unit vector lies in its domain. The proof never divides by ΔH. No assertion about a driven open system is made.

[Fency, Chatterjee and Bhattacharyya, 2504.07931.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2504.07931.html) · [arXiv 2504.07931v1](https://arxiv.org/abs/2504.07931v1) · [#S1.p1.1](https://arxiv.org/html/2504.07931v1#S1.p1.1)

`QM.SpeedLimit.angular`, `QM.SpeedLimit.ray_angle`, `QM.SpeedLimit.survival`, `QM.Bounded.mandelstam_tamm`, `QM.Bounded.orthogonalization`, `QM.Spectral.energySpread_eq`, `QM.Spectral.mandelstam_tamm`, `QM.Spectral.orthogonalization`, `QM.Spectral.survival`, `QM.Spin.transverse_spread`, `QM.Spin.speed_limit_saturated`, `QM.Spin.earliest_flip`

### evolution.zeno · bound and limit

The probability of n successful projections onto the initial ray equals |⟨ψ,U(t/n)ψ⟩|²ⁿ. Its deficit from one is at most (ΔE |t|/ℏ)²/n, so the probability tends to one. For transverse spin this suppresses a certain flip.

Use an ideal selective projection at each step and n ≥ 1. The prepared unit vector belongs to the self-adjoint Hamiltonian’s domain. The finite-step estimate follows from the geometric speed limit, without an additional short-time hypothesis.

[P. Facchi and M. Ligabò, artzeno.tex, lines 374–406](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0911.2201/artzeno.tex#L374-L406) · [arXiv 0911.2201](https://arxiv.org/abs/0911.2201)

`QM.Zeno.probability_eq`, `QM.Zeno.failure_bound`, `QM.Zeno.spectral_failure`, `QM.Zeno.spectral_limit`, `QM.Spin.monitored_formula`, `QM.Spin.suppressed_flip`

### evolution.zeno_phase · operator limit

For a one-dimensional projection P onto ψ, the product (P U(t/n) P)ⁿ converges in operator norm to exp(−it ⟨H⟩/ℏ) P. The surviving amplitude retains the mean-energy phase.

For the physical specialization ψ is normalized and belongs to D(H). The scalar limit uses only differentiability of the survival amplitude at zero and its initial value one.

[P. Facchi and M. Ligabò, artzeno.tex, lines 236–252](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0911.2201/artzeno.tex#L236-L252) · [arXiv 0911.2201](https://arxiv.org/abs/0911.2201)

`QM.Zeno.amplitude_limit`, `QM.Zeno.product_eq`, `QM.Zeno.product_limit`, `QM.Zeno.amplitude_derivative`, `QM.Zeno.spectral_product_limit`

### evolution.mandelstam_tamm · speed limit

The projective angle swept out between two times is at most the energy standard deviation times elapsed time divided by ℏ. The bound includes stationary states.

Use a self-adjoint Hamiltonian, a normalized initial vector in its domain and positive ℏ. The energy deviation is computed from the spectral probability measure.

[K. Bolonek-Lason, J. Gonera and P. Kosinski, Classical_and_quantum_speed_limits_1406b.tex, lines 55–58](https://github.com/quantum-journal/o3po/blob/6796426903430536fa8f78709b397fd85459c47f/tests/resources/arxiv/1902.02110v6.tar.gz) · [arXiv 1902.02110v6](https://arxiv.org/abs/1902.02110v6)

`QM.Spectral.variance`, `QM.Spectral.energySpread_eq`, `QM.Spectral.mandelstam_tamm`, `QM.Spectral.orthogonalization`

### evolution.survival · sharp bound

The survival probability is bounded below by cos²(ΔE t/ℏ) up to the first possible orthogonalization time. A spin initially along Z and driven about X attains the bound.

Require ΔE |t|/ℏ ≤ π/2 and a normalized vector in the Hamiltonian domain. For the spin model ΔE = ℏ|ω|/2.

[K. Bolonek-Lason, J. Gonera and P. Kosinski, Classical_and_quantum_speed_limits_1406b.tex, lines 213–218](https://github.com/quantum-journal/o3po/blob/6796426903430536fa8f78709b397fd85459c47f/tests/resources/arxiv/1902.02110v6.tar.gz) · [arXiv 1902.02110v6](https://arxiv.org/abs/1902.02110v6)

`QM.Spectral.survival`, `QM.Spin.speed_limit_saturated`, `QM.Spin.transverse_overlap`, `QM.Spin.transverse_spread`

### evolution.ensemble_zeno · prediction

For a π pulse divided into n equal intervals with unread Z tests, the final excited population is (1 − cosⁿ(π/n))/2. It goes to zero. At n = 2 the probability of ending in the initial level is 1/2, while the probability of remaining there at every test is 1/4.

Start in positive Z, evolve with a constant transverse field and sum both branches of each ideal instantaneous readout. The idealization omits finite optical pulse durations, pumping and environmental noise.

[W. M. Itano, zeno_itano_2.tex, lines 258–276](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0612187/zeno_itano_2.tex#L258-L276) · [arXiv quant-ph/0612187](https://arxiv.org/abs/quant-ph/0612187)

`QM.Spin.transverse_rotation`, `QM.Spin.populations`, `QM.Spin.itano_formula`, `QM.Spin.finalDown_bound`, `QM.Spin.finalDown_limit`, `QM.Spin.two_pulses`

### evolution.trotter · operator splitting

Using n successive pairs of steps of length t/n for A and B approximates the evolution generated by A+B. The operator norm error is at most ‖AB−BA‖ t²/(2nℏ²). Commuting terms give exact agreement.

Equation (5) motivates the splitting. Here A and B are bounded self-adjoint operators on a complex Hilbert space, ℏ > 0, n ≥ 1 and time is real. This does not justify a truncation of an unbounded field Hamiltonian.

[L. Lamata, srep43768.pdf](https://github.com/manjunath5496/999-Quantum-Physics-Articles/blob/6be8c6edf58c397d8c643710796bf0df2394f1f7/srep43768.pdf) · [arXiv 1608.08025](https://arxiv.org/abs/1608.08025) · [DOI 10.1038/srep43768](https://doi.org/10.1038/srep43768) · [PDF page 2](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/srep43768.pdf#page=2)

`QM.ProductFormula.commutator_bound`, `QM.ProductFormula.power_error`, `QM.ProductFormula.split_error`, `QM.ProductFormula.trotter_error`, `QM.ProductFormula.trotter`, `QM.ProductFormula.split_exact`, `QM.ProductFormula.trotter_detection`

### evolution.strang · symmetric splitting

Placing the B step between two A half-steps reduces the n-step operator norm error to at most (‖[A,[A,B]]‖ + 2‖[B,[B,A]]‖)|t|³/(24n²ℏ³). The final probability error for any effect and any input state is at most twice this bound.

Compare the symmetric order and double commutators in Appendix C. The source considers an effective Hamiltonian and energy error. The bound here follows directly by integrating the evolution error for bounded self-adjoint A and B, n ≥ 1 and ℏ > 0.

[M. Reiher et al., ptl(193).pdf](https://github.com/manjunath5496/Quantum-Algorithm-Papers/blob/6a41db09af7b33d5729a9af3141f9ca3596ee8db/ptl%28193%29.pdf) · [arXiv 1605.03590v2](https://arxiv.org/abs/1605.03590v2) · [PDF page 12](https://arxiv.org/pdf/1605.03590v2#page=12)

`QM.ProductFormula.expand_left`, `QM.ProductFormula.expand_right`, `QM.ProductFormula.strang_step_error`, `QM.ProductFormula.strang_error`, `QM.ProductFormula.strang`, `QM.ProductFormula.born_lipschitz`, `QM.ProductFormula.detection_error`, `QM.ProductFormula.strang_detection`, `QM.ProductFormula.spin_brackets`, `QM.ProductFormula.spin_pulses`

### evolution.zeno_subspace · repeated subspace measurements

For Kₙ = (P exp(−itA/(nℏ))P)ⁿ, the survival probability is Tr(KₙρKₙ*). The loss from the initial probability of P is between zero and ‖AP−PA‖²t²/(nℏ²). It vanishes in the limit even for mixed states.

Use an orthogonal projection P, a bounded self-adjoint A and n ≥ 1. The source starts in the subspace. The initial test here allows arbitrary preparations, so the limit equals the initial Born probability of P. No conditioning on zero-probability branches is needed.

[P. Facchi and M. Ligabò, artzeno.tex, lines 205–266](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0911.2201/artzeno.tex#L205-L266) · [arXiv 0911.2201](https://arxiv.org/abs/0911.2201)

`QM.ProductFormula.success_trace`, `QM.ProductFormula.success_ket`, `QM.ProductFormula.zeno_loss`, `QM.ProductFormula.zeno_state`, `QM.ProductFormula.survival_limit`

### evolution.zeno_dynamics · effective Hamiltonian

The repeated product Kₙ converges to exp(−itPAP/ℏ)P in operator norm. Its error is at most ‖AP−PA‖²t²/(2nℏ²). Testing an arbitrary detector after the successful branch gives a joint probability with a uniform error bound.

The cited finite-rank result treats a wider class of Hamiltonians using spectral tails. For bounded A the cutoffs eventually do nothing. The present proof assumes boundedness and works for P of any rank, including zero.

[P. Facchi and M. Ligabò, artzeno.tex, lines 546–573](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0911.2201/artzeno.tex#L546-L573) · [arXiv 0911.2201](https://arxiv.org/abs/0911.2201)

`QM.ProductFormula.compressed_selfAdjoint`, `QM.ProductFormula.confined_range`, `QM.ProductFormula.compress_error`, `QM.ProductFormula.zeno_error`, `QM.ProductFormula.zeno`, `QM.ProductFormula.detection_born`, `QM.ProductFormula.zeno_detection`

## Spectral

### spectral.reconstruction · specialization

The spectral integral of the real coordinate reconstructs each matrix element of the operator on its domain. Finite second spectral moment characterizes this domain.

Take a self-adjoint, possibly unbounded operator on a complex Hilbert space. The reconstruction takes one domain vector and an arbitrary test vector.

[Simon Rea, notes on lectures by Frederic P. Schuller, 10inverse.tex, lines 4–10](https://github.com/sreahw/schuller-quantum/blob/aabdd400ec8a90d1071c04da388f1e68e5b7053e/qt/10inverse.tex#L4-L10)

`QM.Spectral.resolution`, `QM.Spectral.reconstruct`, `QM.Spectral.domain_iff_second_moment`

### spectral.law · consequence

The spectral event operators are projections. The squared norm of each projected vector gives a countably additive law on Borel sets.

Use a self-adjoint operator and a normalized vector. The law applies even outside the operator domain. For countable additivity take pairwise disjoint measurable events.

[Simon Rea, notes on lectures by Frederic P. Schuller, 10inverse.tex, lines 35–46](https://github.com/sreahw/schuller-quantum/blob/aabdd400ec8a90d1071c04da388f1e68e5b7053e/qt/10inverse.tex#L35-L46)

`QM.Spectral.event_projection`, `QM.Spectral.energyLaw`, `QM.Spectral.energyLaw_event`, `QM.Spectral.energyLaw_union`

### spectral.conservation · consequence

Unitary evolution commutes with the energy projections and preserves the complete energy distribution. On domain vectors it also preserves the energy expectation.

The Hamiltonian is time independent and self-adjoint. Use positive ℏ. The probability law requires only a normalized vector.

[Simon Rea, notes on lectures by Frederic P. Schuller, 01axioms.tex, lines 333–348](https://github.com/sreahw/schuller-quantum/blob/aabdd400ec8a90d1071c04da388f1e68e5b7053e/qt/01axioms.tex#L333-L348)

`QM.Spectral.unitary`, `QM.Spectral.commute_event`, `QM.Spectral.law_conserved`, `QM.Spectral.preserves_domain`, `QM.Spectral.intertwines`, `QM.Spectral.energy_conserved`

### spectral.stone · consequence

Every strongly continuous one-parameter unitary group has a unique self-adjoint Hamiltonian in the convention U(t) = exp(−itH/ℏ). Conversely a self-adjoint Hamiltonian gives such a group.

Fix ℏ positive on a complex Hilbert space. Equality of propagators is equality as operators at all real times, including their phases.

[Gabriele Carcassi, Tobias Thrien, Christine A. Aidala, QuantumOntologySI2.tex, lines 397–401](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2026-QuantumOntologySI/QuantumOntologySI2.tex#L397-L401) · [arXiv 2612.29586](https://arxiv.org/abs/2612.29586)

`QM.Spectral.IsPropagator`, `QM.Spectral.propagator`, `QM.Spectral.strong_continuity`, `QM.Spectral.generator_at_zero`, `QM.Spectral.hamiltonian_unique`, `QM.Spectral.stone`

### spectral.solution · consequence

A vector has a differentiable orbit exactly when it belongs to the generator domain. Domain initial data yield a unique strong Schrödinger solution.

Use the unitary evolution generated by a time-independent self-adjoint Hamiltonian and positive ℏ. The strong solution stays in the domain at every time.

[Gabriele Carcassi, Tobias Thrien, Christine A. Aidala, QuantumOntologySI2.tex, lines 397–401](https://github.com/assumptionsofphysics/assumptionsofphysics/blob/a9a9c02ad9bcfabbfa4c1c629b98804e7bdda75f/Articles/2026-QuantumOntologySI/QuantumOntologySI2.tex#L397-L401) · [arXiv 2612.29586](https://arxiv.org/abs/2612.29586)

`QM.Spectral.domain_iff_differentiable`, `QM.Spectral.derivative`, `QM.Spectral.schrodinger`, `QM.Spectral.existsUnique_solution`, `QM.Spectral.agrees_bounded`

### spectral.borel_probability · postulate

The probability that a self-adjoint observable takes a value in a Borel set Δ is ⟨ψ,E(Δ)ψ⟩ = ‖E(Δ)ψ‖². These probabilities are countably additive on disjoint events.

Use a unit vector and the spectral measure of the observable on a complex Hilbert space. Defining the event probability requires no assumption that ψ lies in the operator domain.

[Landsman, reformatted TeX, 0804.4849.tex, lines 327–330](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0804.4849/0804.4849.tex#L327-L330) · [arXiv 0804.4849](https://arxiv.org/abs/0804.4849)

`QM.Spectral.event_projection`, `QM.Projective.expectation`, `QM.Spectral.energyLaw_event`, `QM.Spectral.energyLaw_union`

### spectral.energy_statistics · generalization

The energy law has mean Re ⟨ψ,Hψ⟩ and second moment ‖Hψ‖². Its mean square deviation from E is ‖Hψ − Eψ‖². Taking E equal to the mean gives the variance. The law is a point mass at E exactly for an eigenvector of energy E.

Take a self-adjoint Hamiltonian and a unit vector. The moment formulas require ψ in the domain of H, with no extra assumption on H²ψ. A point-mass law itself implies domain membership.

[QuadriviumPress, ch-03-operators-measurement.md, lines 453–476](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L453-L476)

`QM.Spectral.first_moment`, `QM.Spectral.second_moment`, `QM.Spectral.residual_norm`, `QM.Spectral.variance`, `QM.Spectral.law_dirac_iff`, `QM.Wave.spectral_quadratic_moment`, `QM.Wave.spectral_variance`, `QM.Wave.spectral_variance_finite_iff`, `QM.Wave.spectral_variance_differentiable_iff`

### spectral.stationary_state · consequence

An energy eigenvector evolves by the scalar phase exp(−iEt/ℏ). This phase has unit modulus, so every fixed projective measurement retains its probabilities.

Use a time-independent self-adjoint Hamiltonian, positive ℏ and an eigenvector in its domain. Normalize the vector when interpreting squared projection norms as probabilities.

[QuadriviumPress, ch-04-time-evolution.md, lines 172–191](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L172-L191)

`QM.Spectral.phase_norm`, `QM.Spectral.evolve_eigenvector`, `QM.Projective.weight_phase`

### spectral.energy_basis · degenerate energy levels

For a Hamiltonian diagonal in a complete orthonormal basis, the spectral measure of a state is the sum of point masses weighted by its squared coefficient magnitudes. A repeated energy receives the sum over its whole eigenspace. Evolution changes each coefficient by the stationary phase and preserves every such probability.

The spectral expansion in the text is extended to an arbitrary Hilbert basis with real energy levels. The state need not belong to the domain of the Hamiltonian. Probability normalization requires a unit vector.

[QuadriviumPress, ch-03-operators-measurement.md, lines 733–751](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L733-L751)

`QM.Wave.EnergyBasis.mode_law`, `QM.Wave.EnergyBasis.event_coefficient`, `QM.Wave.EnergyBasis.event_hasSum`, `QM.Wave.EnergyBasis.diagonalMeasure_eq_sum`, `QM.Wave.EnergyBasis.evolve_hasSum`, `QM.Wave.EnergyBasis.evolve_coefficient`, `QM.Wave.EnergyBasis.probability_evolve`, `QM.Wave.EnergyBasis.survival_amplitude`

### spectral.trial_planes · variational energies and multiplicity

If the strict spectral rank below E is less than k and the rank through E is at least k, then E is the least uniform upper bound attainable by a k-dimensional trial space. Through principal level N the spinless Coulomb count is N(N+1)(2N+1)/6.

The formal results use the operator domain. The equivalent dual formulation imposes fewer than k orthogonality constraints. The source uses a form domain. Both ranks must be finite and the upper band must lie in the domain. These conditions are proved for the hydrogen application.

[M. Kaminaga, T. Mine and F. Nakano, source0.tex, lines 1910–1951](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/160268/source0.tex#L1910-L1951) · [arXiv 2406.02256v2](https://arxiv.org/abs/2406.02256v2)

`QM.Spectral.mem_band`, `QM.Spectral.band_union`, `QM.Spectral.trial_lower`, `QM.Spectral.minmax`, `QM.Coulomb.partialBound_lt`, `QM.Coulomb.partialBound_le`, `QM.Coulomb.lowerSpace_count`, `QM.Coulomb.counting_function`, `QM.Coulomb.bound_domain_norm`, `QM.Coulomb.lowerSpace_domain`, `QM.Coulomb.trial_bound`, `QM.Coulomb.minmax`, `QM.Spectral.orthogonal_band`, `QM.Spectral.weak_duality`, `QM.Spectral.maxmin`, `QM.Coulomb.constrained_lower`, `QM.Coulomb.maxmin`

### spectral.gap_variance · residual and the two-energy identity

If the open interval (a,b) misses the spectrum, then the variance is at least (m−a)(b−m), with m the mean. Equality holds precisely for states supported on a and b. When m < b this gives the Temple lower bound on a.

The paper gives the identity in a two-dimensional compression. The Lean statement uses a normalized vector of the full self-adjoint operator and an actual spectral gap. It includes continuous spectra outside the interval.

[M. Bachmayr, S. Krämer and M. Pfeffer, source0.tex, lines 2271–2293](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/198666/source0.tex#L2271-L2293) · [arXiv 2604.16118v1](https://arxiv.org/abs/2604.16118v1)

`QM.Spectral.quadratic_identity`, `QM.Spectral.gap_variance`, `QM.Spectral.gap_variance_eq_iff`, `QM.Spectral.temple`, `QM.Coulomb.level_variance`, `QM.Coulomb.level_variance_eq`, `QM.Coulomb.temple_bounds`

### spectral.point_return · Pure point subspace and quantum recurrence

The pure point projection is the unconditional sum of sharp energy projections. Its range consists exactly of states with precompact time orbit. Equivalently, for each tolerance there is a finite waiting time such that every interval of that length contains a return within tolerance.

Complex Hilbert space, self-adjoint generator, positive ℏ. Each state has a countable set of sharp energies. Global separability is unnecessary. The text introduces the spectral split. The uniform return formulation is derived in Lean. Returns allow no adjustment of a global phase.

[TBT, ch02_Hilbert.tex, lines 431–449](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch02_Hilbert.tex#L431-L449)

`QM.Spectral.mem_continuousSpace`, `QM.Spectral.continuousSpace_closed`, `QM.Spectral.pointSpace_closed`, `QM.Spectral.pointSpace_orthogonal`, `QM.Spectral.pointPart_mem`, `QM.Spectral.pointPart_eq_self`, `QM.Spectral.continuous_residual`, `QM.Spectral.event_pointPart`, `QM.Spectral.sharp_mem_pointSpace`, `QM.Spectral.sharp_phase`, `QM.Spectral.sharp_support`, `QM.Spectral.sharp_sum_on`, `QM.Spectral.event_countable_point`, `QM.Spectral.pointPart_eq_event`, `QM.Spectral.sharp_sum`, `QM.Spectral.compact_combine`, `QM.Spectral.sharp_orbit`, `QM.Spectral.finite_sharp_orbit`, `QM.Spectral.point_orbit`, `QM.Spectral.continuous_precompact_zero`, `QM.Spectral.point_orbit_iff`, `QM.Spectral.compact_orbit_iff`, `QM.Spectral.orbit_dist`, `QM.Spectral.point_recurrent`, `QM.Spectral.recurrent_orbit`, `QM.Spectral.uniformReturn_iff`

## Composite

### composite.ensemble · consequence

One pure-state spectral ensemble of a density matrix reproduces all finite POVM probabilities by classical averaging.

Use a finite-dimensional state with a positive, complete measurement family. The outcome operator need not be a projection.

[Vincent Russo, preliminaries.tex, lines 495–503](https://github.com/vprusso/phd_thesis/blob/d68b221c1db61ffb146c18d3027681ee0eb0fe29/thesis/preliminaries.tex#L495-L503) · [arXiv 1704.07375](https://arxiv.org/abs/1704.07375)

`QM.Composite.born`, `QM.Composite.spectral_ensemble`, `QM.Composite.trace_pure`, `QM.Composite.born_pure`

### composite.partial_trace · consequence

The reduced state reproduces local expectations. The Bell state Φ⁺ reduces to the uniform one-qubit state.

Use finite-dimensional systems. A local observable acts by the identity on the other tensor factor.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 414–461](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L414-L461)

`QM.Composite.local_left`, `QM.Composite.local_right`, `QM.Composite.pair_reduced`, `QM.Composite.pair_expectation`

### composite.locality · consequence

A trace-preserving local quantum operation cannot change the remote marginal. This includes unread measurements with general finite POVMs.

Use finite-dimensional density operators and completely positive trace-preserving maps. Pool all outcomes of the remote operation.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 495–533](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L495-L533)

`QM.Composite.marginals`, `QM.Composite.no_signal_to_left`, `QM.Composite.no_signal_to_right`, `QM.Composite.measurements_no_signal`

### composite.entanglement · consequence

For a pure bipartite preparation, entanglement is equivalent to a reduced state having purity different from one.

Both systems are finite dimensional. The joint state is pure.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 781–804](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L781-L804)

`QM.Composite.entangled_iff_mixed`, `QM.Composite.pair_entangled`

### composite.entropy · convention

A maximally entangled pair of local dimension d has joint entropy zero, marginal entropies ln d and quantum conditional entropy −ln d.

Use positive finite dimension and natural logarithms. At d = 2 each marginal entropy is ln 2 nats, equal to the one bit used by the source.

[QuadriviumPress, ch-05-composite-entanglement.md, lines 867–879](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L867-L879)

`QM.Composite.maximally_entangled_entropy`, `QM.Composite.pair_entropy`

### composite.dephasing · specialization

The qubit phase-flip channel fixes populations and multiplies off-diagonal entries by exp(−γt). Its semigroup solves the dephasing master equation and converges entrywise to the diagonal for positive γ.

Use nonnegative rate and time. Apply the identity with probability (1+exp(−γt))/2 and Pauli Z with the complementary probability. This model isolates loss of coherence.

[QuadriviumPress, ch-12-modern-applications.md, lines 232–261](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-12-modern-applications.md#L232-L261)

`QM.Dephasing.channel`, `QM.Dephasing.channel_apply`, `QM.Dephasing.populations`, `QM.Dephasing.coherence`, `QM.Dephasing.channel_zero`, `QM.Dephasing.semigroup`, `QM.Dephasing.master_equation`, `QM.Dephasing.limit`, `QM.Dephasing.remote_marginal`

### composite.spectral_weights · consequence

The eigendecomposition in Proposition 1, equation (6), uses the positive eigenvalues of a density operator as ensemble probabilities. A single such ensemble reproduces all finite POVM probabilities.

The density matrix is positive semidefinite with trace one in finite dimension. The Lean sum retains zero-weight terms for the kernel. The POVM identity follows from linearity.

[Cariolaro and Ruffa, 2406.15615.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2406.15615.html) · [arXiv 2406.15615v1](https://arxiv.org/abs/2406.15615v1) · [#S2.E6](https://arxiv.org/html/2406.15615v1#S2.E6) · [#Thmprop1.p2.5](https://arxiv.org/html/2406.15615v1#Thmprop1.p2.5) · [#S2.SS4.2.p1.11](https://arxiv.org/html/2406.15615v1#S2.SS4.2.p1.11)

`QM.Composite.spectral_ensemble`, `QM.Composite.born`

### composite.lindblad_z · specialization

Keeping only the Pauli Z dissipator in equation (III.20) gives dρ/dt = (γ/2)(ZρZ† − ρ). Populations stay fixed and coherences acquire the factor exp(−γt).

Use one qubit, zero Hamiltonian and no relaxation or photon leakage. Since Z†Z = I, the coefficient γφ of the source dissipator is γ/2 in the Lean convention. Take nonnegative time and rate for the physical channel.

[Sakhouf, 2401.07302.pdf](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2401.07302.pdf) · [arXiv 2401.07302v1](https://arxiv.org/abs/2401.07302v1) · [PDF page 76](https://arxiv.org/pdf/2401.07302v1#page=76)

`QM.Dephasing.master_equation`, `QM.Dephasing.populations`, `QM.Dephasing.coherence`

## Scattering

### scattering.tunneling · prediction

For 0 < E < V₀ the transmission is T = 1/(1 + V₀² sinh²(κa)/(4E(V₀−E))). At fixed energy and height, exp(2κa) T tends to 16E(V₀−E)/V₀² as the width a tends to infinity.

Use a one-dimensional rectangular barrier with equal exterior potentials set to zero, positive mass, width and ℏ, and κ = √(2m(V₀−E))/ℏ. A stationary scattering wave is normalized by the incident amplitude.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 460–505](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L460-L505)

`QM.Scattering.subbarrier_solution`, `QM.Scattering.Problem.unit_flux`, `QM.Scattering.Problem.transmission_below`, `QM.Scattering.Problem.thick_asymptotic`, `QM.Scattering.Problem.thick_ratio`

### scattering.threshold · prediction

Above the barrier, perfect transmission occurs exactly when the width contains an integer number of interior half wavelengths. At the threshold E = V₀, the transmission is continuous and equals 1/(1 + mV₀a²/(2ℏ²)).

Take V₀ > 0, equal zero exterior potentials and positive m, a, ℏ. The interior wave number above the barrier is √(2m(E−V₀))/ℏ. The threshold solution is affine inside the barrier.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 519–541](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L519-L541)

`QM.Scattering.Problem.transmission_above`, `QM.Scattering.Problem.resonance_iff`, `QM.Scattering.Problem.transmission_threshold`, `QM.Scattering.Problem.threshold_limit`

### scattering.wave_operators · time-dependent wave operators

For every real square-integrable potential on three-dimensional Euclidean space, both incoming and outgoing strong limits exist on the entire free Hilbert space. The wave operators are isometries and intertwine the two dynamics and their energy measurements.

The reference supplies the strong-limit convention in a different two-dimensional electromagnetic model. The Lean result uses a scalar potential, m > 0 and ℏ > 0. It derives a dense family of Gaussian estimates and applies Cook’s criterion. Equality of the two ranges is a separate condition.

[P. D'Ancona, X. Gao and J. Zhang, source0.tex, lines 1309–1323](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/209630/source0.tex#L1309-L1323) · [arXiv 2609.07464v1](https://arxiv.org/abs/2609.07464v1)

`QM.WaveOperators.cook`, `QM.WaveOperators.Potential.relative_bound`, `QM.WaveOperators.Particle.total_selfAdjoint`, `QM.WaveOperators.Gaussian.packet_span`, `QM.WaveOperators.Particle.dispersion`, `QM.WaveOperators.Particle.exists_wave`, `QM.WaveOperators.Particle.wave_asymptotic`, `QM.WaveOperators.Particle.packet_asymptote_error`, `QM.WaveOperators.WaveOperator.intertwines`, `QM.WaveOperators.WaveOperator.energyLaw`, `QM.WaveOperators.Particle.S_unitary_iff`, `QM.WaveOperators.Particle.S_energy`

### scattering.gaussian_cook · Cook criterion for Gaussian probes

Integrability of the interaction along the free evolution on a total family gives strong wave operators. Three-dimensional Gaussian probes satisfy this for real square-integrable potentials.

The notes label incoming by plus. Lean names the two time directions and retains ℏ. The specific potential theorem here treats L² on three-dimensional Euclidean space.

[TBT, ch03_ScatteringOperator_1P.tex, lines 644–706](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L644-L706)

`QM.WaveOperators.compareAt_derivative`, `QM.WaveOperators.CookBound.integrable_deriv`, `QM.WaveOperators.CookBound.converges`, `QM.WaveOperators.CookBound.error_le`, `QM.WaveOperators.cook`, `QM.WaveOperators.Gaussian.packet_span`, `QM.WaveOperators.Particle.dispersion`, `QM.WaveOperators.Particle.exists_wave`, `QM.WaveOperators.Particle.wave_asymptotic`, `QM.WaveOperators.WaveOperator.intertwines`

### scattering.unitarity · equal wave ranges and unitarity

Equality of the incoming and outgoing wave ranges implies unitarity of S. For sufficiently small bounded, integrable potentials the ranges fill the space and the spectrum is purely absolutely continuous.

The source assumes asymptotic completeness. Lean proves the range criterion in both directions. It derives completeness under an explicit smallness condition using an integrable kernel bound and a reverse Cook estimate.

[TBT, ch03_ScatteringOperator_1P.tex, lines 528–551](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L528-L551)

`QM.WaveOperators.Particle.S_unitary_iff`, `QM.WaveOperators.Particle.S_energy`, `QM.WaveOperators.Factored.reverse_cook`, `QM.WaveOperators.Localizer.complete`, `QM.WaveOperators.Particle.small_surjective`, `QM.WaveOperators.Particle.small_S_unitary`, `QM.WaveOperators.Particle.small_absolutelyContinuous`, `QM.WaveOperators.Particle.small_spectrum`, `QM.WaveOperators.Particle.ballWell_complete`, `QM.WaveOperators.Particle.ballWell_continuousSpectrum`

### scattering.first_born · first term of the time-dependent scattering expansion

The first derivative at zero coupling of a scattering matrix element is −i/ℏ times the time integral of the free transition matrix element of the potential. A nonzero weak spherical step can transfer positive probability to an initially empty angular sector.

The source uses plane waves formally. Lean uses square-integrable probes with finite contact integrals and a bounded square-integrable perturbation, and proves a quadratic error. The spherical step, angular and position detector consequences are deductions.

[TBT, ch10_BornSeries.tex, lines 346–366](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch10_BornSeries.tex#L346-L366)

`QM.WaveOperators.Localizer.wave_integral`, `QM.WaveOperators.Localizer.firstBorn_formula`, `QM.WaveOperators.Localizer.firstBorn_error`, `QM.WaveOperators.Localizer.firstBorn_derivative`, `QM.WaveOperators.Localizer.scattering_not_scalar`, `QM.WaveOperators.Localizer.firstBorn_ball_ne`, `QM.WaveOperators.Particle.ball_scattering`, `QM.WaveOperators.Particle.exists_nontrivial_interval`, `QM.WaveOperators.Particle.ball_angular_transfer`, `QM.WaveOperators.Particle.ball_sector_experiment`

### scattering.dyson · ordered scattering expansion

The time-ordered iteration gives a norm-convergent series of incoming and outgoing wave vectors at sufficiently small coupling. Pairing the two expansions gives a convergent scattering amplitude series. The second-order term has coefficient −1/ℏ², with an explicit cubic bound on the remainder. Separate probe results for real bounded square-integrable potentials identify the second-order amplitude by a limit and give the forward optical identity without assuming completeness or convergence of the full series. The associated detection theorems give the leading quadratic probability in initially empty events and a deficit of smaller order than the squared coupling.

The source writes finite-time Dyson iteration with ℏ = 1. Lean uses a bounded factorization, integrable probe contacts and a time-integrable bound on the free kernel for the infinite-time estimates. A separate Gaussian theorem gives an explicit sufficient condition. It makes no assertion of convergence at arbitrarily large coupling.

[TBT, ch10_BornSeries.tex, lines 320–342](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch10_BornSeries.tex#L320-L342)

`QM.WaveOperators.Localizer.duhamel_all`, `QM.WaveOperators.Localizer.iterate_step`, `QM.WaveOperators.Localizer.iterate_bound`, `QM.WaveOperators.Localizer.waveCoefficient_bound`, `QM.WaveOperators.Localizer.expansion_exact`, `QM.WaveOperators.Localizer.wave_remainder_bound`, `QM.WaveOperators.Localizer.summable_norm_wave`, `QM.WaveOperators.Localizer.wave_hasSum`, `QM.WaveOperators.Localizer.pairTerms_summable`, `QM.WaveOperators.Localizer.matrix_remainder_bound`, `QM.WaveOperators.Localizer.summable_norm_matrix`, `QM.WaveOperators.Localizer.matrix_hasSum`, `QM.WaveOperators.Localizer.matrixCoefficient_zero`, `QM.WaveOperators.Localizer.matrixCoefficient_one`, `QM.WaveOperators.Localizer.matrixCoefficient_two`, `QM.WaveOperators.Localizer.secondBorn_formula`, `QM.WaveOperators.Localizer.secondBorn_error`, `QM.WaveOperators.Localizer.root_ratio`, `QM.WaveOperators.Localizer.couple_small`, `QM.WaveOperators.Localizer.packet_wave_hasSum`, `QM.WaveOperators.Localizer.packet_matrix_hasSum`, `QM.WaveOperators.Localizer.wave_analytic`, `QM.WaveOperators.Localizer.matrix_analytic`, `QM.WaveOperators.Localizer.wave_derivatives`, `QM.WaveOperators.Localizer.matrix_derivatives`, `QM.WaveOperators.Localizer.second_derivative`, `QM.WaveOperators.Localizer.wave_conservation`, `QM.WaveOperators.Localizer.wave_conservation_one`, `QM.WaveOperators.Localizer.wave_conservation_two`, `QM.WaveOperators.Localizer.optical_identity`, `QM.WaveOperators.Localizer.optical_forward`, `QM.WaveOperators.Localizer.wave_derivative`, `QM.WaveOperators.Localizer.S_limit`, `QM.WaveOperators.Localizer.S_derivative`, `QM.WaveOperators.Localizer.orbitResponse_limit`, `QM.WaveOperators.Localizer.halfSecond_limit`, `QM.WaveOperators.Localizer.halfSecond_formula`, `QM.WaveOperators.Localizer.secondResponse_limit`, `QM.WaveOperators.Localizer.weak_expansion`, `QM.WaveOperators.Localizer.weak_second_limit`, `QM.WaveOperators.Localizer.weak_optical_identity`, `QM.WaveOperators.Localizer.weak_optical_forward`, `QM.WaveOperators.Localizer.weakSecondBorn_formula`, `QM.WaveOperators.Localizer.weakSecondBorn_eq`, `QM.WaveOperators.Localizer.S_eq_add`, `QM.WaveOperators.Localizer.unrecovered_limit`, `QM.WaveOperators.Localizer.deficit_eq`, `QM.WaveOperators.Localizer.deficit_limit`, `QM.WaveOperators.Localizer.absent_limit`, `QM.WaveOperators.Localizer.orthogonalPart_norm`, `QM.WaveOperators.Localizer.survival_loss_limit`, `QM.WaveOperators.Localizer.empty_velocity_eq`, `QM.WaveOperators.Localizer.empty_velocity_uniform`, `QM.WaveOperators.Localizer.empty_velocity_limit`, `QM.WaveOperators.Localizer.eventually_small`, `QM.WaveOperators.Localizer.empty_flight_uniform`, `QM.WaveOperators.Localizer.empty_sector_uniform`

### scattering.local_escape · local decay and confinement

On absolutely continuous energy subspaces, a measurement compact on graph-bounded sets has vanishing local norm at both ends of time. In the three-dimensional Coulomb model the probability outside a sufficiently large ball at sufficiently late times approaches the continuum weight. The bound part remains uniformly confined. For arbitrary self-adjoint generators zero weight at every single energy is equivalent to vanishing mean squared signal for every compact probe. The proof gives the exact time-averaged transition probability for arbitrary vectors, including coherent contributions inside degenerate levels.

The abstract argument uses a spectral event with absolutely continuous diagonal measures. The Coulomb proof establishes graph compactness of bounded spatial cutoffs separately. The cutoff on the whole Hilbert space need not be compact. The required time threshold may depend on the radius.

[TBT, ch02_Hilbert.tex, lines 455–472](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch02_Hilbert.tex#L455-L472)

`QM.Spectral.event_domain`, `QM.Spectral.graph_decay_domain`, `QM.Spectral.event_graph_decay`, `QM.Coulomb.detector_bound`, `QM.Coulomb.detector_compact`, `QM.Coulomb.detector_graph_compact`, `QM.Coulomb.local_continuum`, `QM.Coulomb.propagate_split`, `QM.Coulomb.local_asymptote`, `QM.Coulomb.escape_probability`, `QM.Coulomb.repulsive_escape`, `QM.Coulomb.local_return`, `QM.Coulomb.local_return_probability`, `QM.Coulomb.mass_exhaustion`, `QM.Coulomb.outside_sq`, `QM.Coulomb.outside_tendsto`, `QM.Coulomb.partial_outside`, `QM.Coulomb.bound_tight`, `QM.Coulomb.inside_add_outside`, `QM.Coulomb.measured_bound`, `QM.Coulomb.measured_bound_weight`, `QM.Coulomb.ionization_probability`, `QM.Coulomb.local_escape_iff`, `QM.Coulomb.confinement_iff`, `QM.Coulomb.vector_recurrence_iff`, `QM.Coulomb.radius_first`, `QM.Spectral.phase_mixed`, `QM.Spectral.phase_average_mixed`, `QM.Spectral.phase_average_law`, `QM.Spectral.mixed_wiener`, `QM.Spectral.mixed_diagonal_mass`, `QM.Spectral.collision_pair`, `QM.Spectral.TimePair.swap`, `QM.Spectral.TimePair.scale`, `QM.Spectral.TimePair.sub`, `QM.Spectral.TimePair.square`, `QM.Spectral.sharp_diagonal`, `QM.Spectral.diagonal_time_pair`, `QM.Spectral.polarize_time_pair`, `QM.Spectral.transition_time_pair`, `QM.Spectral.transition_series`, `QM.Spectral.transition_mean`, `QM.Spectral.transition_vanish`, `QM.Spectral.totallyBounded_of_cauchy_subsequence`, `QM.Spectral.measured_orbit_domain`, `QM.Spectral.measured_orbit`, `QM.Spectral.finite_probe_bound`, `QM.Spectral.compact_mean_decay`, `QM.Spectral.continuousState_iff`, `QM.Spectral.mean_return_zero_iff`, `QM.Spectral.mean_escape`, `QM.Spectral.rage`, `QM.Spectral.compact_graph`, `QM.Spectral.compact_rank_one`, `QM.Spectral.rage_iff`, `QM.Spectral.graph_rage_iff`

### scattering.dollard · long-range modified wave operators

The Coulomb comparison dynamics includes a momentum-dependent logarithmic phase. With this correction the incoming and outgoing limits exist as linear isometries for all free L² data. The interacting motion is asymptotic to the modified comparison motion in each corresponding direction. Lean also relates the two logarithmic scales, proves spectral intertwining and shows that with nonzero Coulomb coupling only the zero vector admits the ordinary unmodified limit. For these states the velocity detectors converge strongly. The scattering operator has an exact norm-defect identity. A diverging sublinear aperture separates bound particles from continuum particles whenever the continuum part is in the corresponding wave range.

Three space dimensions with potential −k/|q|. We label the direction by the physical time limit since the displayed signs in the source disagree. The Lean modifier uses log|t|. A different scale inside the logarithm changes the reference vector by a time-independent unitary. Existence of the two isometries alone does not prove completeness.

[TBT, ch13_Coulomb.tex, lines 119–146](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L119-L146)

`QM.WaveOperators.Dollard.symbol_eq`, `QM.WaveOperators.Dollard.symbol_measurable`, `QM.WaveOperators.Dollard.modifier_ae`, `QM.WaveOperators.Dollard.reference_norm`, `QM.WaveOperators.Dollard.reference_frequency`, `QM.WaveOperators.Dollard.prepare_screen`, `QM.WaveOperators.Dollard.potential_screen`, `QM.WaveOperators.Dollard.Test.dense`, `QM.WaveOperators.Dollard.Test.mem_symbol`, `QM.WaveOperators.Dollard.Test.prepare_core`, `QM.WaveOperators.Dollard.Test.laplace_bound`, `QM.WaveOperators.Dollard.Test.profile_bound`, `QM.WaveOperators.Dollard.Test.trajectory_derivative`, `QM.WaveOperators.Dollard.Test.trajectory_speed`, `QM.WaveOperators.Dollard.tail_derivative`, `QM.WaveOperators.Dollard.tail_limit`, `QM.WaveOperators.Dollard.screenLoss_limit`, `QM.WaveOperators.Dollard.speed_integrable`, `QM.WaveOperators.Dollard.speed_integral`, `QM.WaveOperators.Dollard.compare_norm`, `QM.WaveOperators.Dollard.compare_dist`, `QM.WaveOperators.Dollard.Test.trajectory_converges`, `QM.WaveOperators.Dollard.Test.trajectory_error`, `QM.WaveOperators.Dollard.Test.preparation_error`, `QM.WaveOperators.Dollard.Test.comparison_converges`, `QM.WaveOperators.Dollard.converges`, `QM.WaveOperators.Dollard.norm_wave`, `QM.WaveOperators.Dollard.asymptote_iff`, `QM.WaveOperators.Dollard.asymptotic`, `QM.WaveOperators.Dollard.Test.wave_error`, `QM.WaveOperators.Dollard.shift_add`, `QM.WaveOperators.Dollard.shift_continuous`, `QM.WaveOperators.Dollard.shift_commutes`, `QM.WaveOperators.Dollard.compare_translate`, `QM.WaveOperators.Dollard.intertwines`, `QM.WaveOperators.Dollard.ordinary_close`, `QM.WaveOperators.Dollard.unshifted_rescale`, `QM.WaveOperators.Dollard.fixed_of_limit`, `QM.WaveOperators.Dollard.symbol_ne`, `QM.WaveOperators.Dollard.fixed_zero`, `QM.WaveOperators.Dollard.ordinary_iff`, `QM.WaveOperators.Dollard.ordinary_space`, `QM.WaveOperators.Dollard.no_ordinary_wave`, `QM.WaveOperators.Dollard.evolve`, `QM.WaveOperators.Dollard.diagonalMeasure`, `QM.WaveOperators.Dollard.energyLaw`, `QM.WaveOperators.Dollard.domain_iff`, `QM.WaveOperators.Dollard.generator`, `QM.WaveOperators.Dollard.event_weight`, `QM.WaveOperators.Dollard.event`, `QM.WaveOperators.Dollard.scatteringSpace_closed`, `QM.WaveOperators.Dollard.scatteringSpace_evolve`, `QM.WaveOperators.Dollard.scatteringSpace_event`, `QM.WaveOperators.Dollard.absolutelyContinuous`, `QM.WaveOperators.Dollard.energy_nonnegative`, `QM.WaveOperators.Dollard.singular_orthogonal`, `QM.WaveOperators.Dollard.eigen_orthogonal`, `QM.WaveOperators.Dollard.not_surjective`, `QM.WaveOperators.Dollard.offset_ae`, `QM.WaveOperators.Dollard.offset_velocityLaw`, `QM.WaveOperators.Dollard.offset_phase`, `QM.WaveOperators.Dollard.energyReference_frequency`, `QM.WaveOperators.Dollard.energy_converges`, `QM.WaveOperators.Dollard.energyWave_range`, `QM.WaveOperators.Dollard.screened_apply`, `QM.WaveOperators.Dollard.screened_eq`, `QM.WaveOperators.Dollard.screened_norm`, `QM.WaveOperators.Dollard.screened_dist`, `QM.WaveOperators.Dollard.profile_density`, `QM.WaveOperators.Dollard.screened_weight`, `QM.WaveOperators.Dollard.Test.screen_error`, `QM.WaveOperators.Dollard.Test.screen_limit`, `QM.WaveOperators.Dollard.screen_limit_of_test`, `QM.WaveOperators.Dollard.screen_limit`, `QM.WaveOperators.Dollard.flight_error`, `QM.WaveOperators.Dollard.Test.flight_error`, `QM.WaveOperators.Dollard.flight_uniform`, `QM.WaveOperators.Dollard.flight`, `QM.WaveOperators.Dollard.energyWave_flight`, `QM.WaveOperators.Dollard.profile_detector`, `QM.WaveOperators.Dollard.screened_detector`, `QM.WaveOperators.Dollard.projection_error`, `QM.WaveOperators.Dollard.velocity_strong`, `QM.WaveOperators.Dollard.velocity_possible`, `QM.WaveOperators.Dollard.velocity_select`, `QM.WaveOperators.Dollard.energy_from_velocity`, `QM.WaveOperators.Dollard.flight_energy_strong`, `QM.WaveOperators.Dollard.back_inner`, `QM.WaveOperators.Dollard.back_apply`, `QM.WaveOperators.Dollard.reconstruct_iff`, `QM.WaveOperators.Dollard.back_defect`, `QM.WaveOperators.Dollard.back_norm_le`, `QM.WaveOperators.Dollard.back_norm_eq_iff`, `QM.WaveOperators.Dollard.back_intertwines`, `QM.WaveOperators.Dollard.back_event`, `QM.WaveOperators.Dollard.flight_in_range`, `QM.WaveOperators.Dollard.S_apply`, `QM.WaveOperators.Dollard.S_star`, `QM.WaveOperators.Dollard.S_amplitude`, `QM.WaveOperators.Dollard.S_defect`, `QM.WaveOperators.Dollard.S_commutes`, `QM.WaveOperators.Dollard.S_event`, `QM.WaveOperators.Dollard.S_unitary_of_eq`, `QM.WaveOperators.Dollard.S_probability_iff`, `QM.WaveOperators.Dollard.S_flight_iff`, `QM.WaveOperators.Dollard.energyS_apply`, `QM.WaveOperators.Dollard.slow_limit`, `QM.WaveOperators.Dollard.flight_ball`, `QM.WaveOperators.Dollard.sublinear_escape`, `QM.WaveOperators.Dollard.bound_outside`, `QM.WaveOperators.Dollard.aperture_bound_of_range`, `QM.WaveOperators.Dollard.aperture_continuum_of_range`, `QM.WaveOperators.Dollard.bound_wave`, `QM.WaveOperators.Dollard.continuum_wave`, `QM.WaveOperators.Dollard.back_bound`, `QM.WaveOperators.Dollard.back_continuum`, `QM.WaveOperators.Dollard.in_range_iff`, `QM.WaveOperators.Dollard.continuum_superposition`, `QM.WaveOperators.Dollard.measurable_gatedEvent`, `QM.WaveOperators.Dollard.gated_strong_of_range`, `QM.WaveOperators.Dollard.gated_flight_of_range`

### scattering.coulomb_complete · Coulomb scattering unitarity and completeness

The Coulomb scattering operator is unitary. Lean proves both modified wave operators have the same range, precisely the nonnegative spectral subspace. Each wave operator composed with its adjoint is the continuum projection. Each is onto the full Hilbert space exactly for k ≤ 0.

Three dimensions, potential −k/|q|, arbitrary real k. The text asserts unitarity. The proof of completeness uses cyclic resolvent spaces in individual angular channels, domination of continuum measures by free energy laws and totality of the radial modes. The scattering operator convention in Lean is the outgoing adjoint times the incoming wave operator. Interchanging the convention gives its adjoint, also unitary.

[TBT, ch13_Coulomb.tex, lines 147–150](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L147-L150)

`QM.WaveOperators.Channel.resolvent_symmetric`, `QM.WaveOperators.Channel.span_closed`, `QM.WaveOperators.Channel.mem_span`, `QM.WaveOperators.Channel.span_invariant`, `QM.WaveOperators.Channel.reflection_intertwines`, `QM.WaveOperators.Channel.evolve_mem`, `QM.WaveOperators.Channel.event_mem`, `QM.WaveOperators.Channel.boundedFunction_mem`, `QM.WaveOperators.ExponentialEnvelope.integrable`, `QM.WaveOperators.ExponentialEnvelope.analytic`, `QM.WaveOperators.ExponentialEnvelope.ae_nonzero`, `QM.WaveOperators.density_null_ae`, `QM.WaveOperators.Particle.free_dominates`, `QM.WaveOperators.Dollard.phaseOfEnergy_measurable`, `QM.WaveOperators.Dollard.phaseOfEnergy_bounded`, `QM.WaveOperators.Dollard.phaseOfEnergy_eq`, `QM.WaveOperators.Dollard.shift_expectation`, `QM.WaveOperators.Dollard.shift_eq_boundedFunction`, `QM.WaveOperators.Dollard.wave_preserves`, `QM.WaveOperators.Dollard.anchor_negative`, `QM.WaveOperators.Dollard.anchor_not_spectrum`, `QM.WaveOperators.Dollard.anchor_resolvent`, `QM.WaveOperators.Dollard.anchor_free`, `QM.WaveOperators.Dollard.coupling_ne`, `QM.WaveOperators.Dollard.quotient_ae`, `QM.WaveOperators.Dollard.potential_eq_quotient`, `QM.WaveOperators.Dollard.recoupled_action`, `QM.WaveOperators.Dollard.mem_free`, `QM.WaveOperators.Dollard.action`, `QM.WaveOperators.Dollard.sturm_resolvent`, `QM.WaveOperators.Dollard.κ_pos`, `QM.WaveOperators.Dollard.represented_iff`, `QM.WaveOperators.Dollard.radial_succ`, `QM.WaveOperators.Dollard.eventSpan_le`, `QM.WaveOperators.Dollard.continuum_mem`, `QM.WaveOperators.Dollard.reconstruct`, `QM.WaveOperators.Dollard.complete`, `QM.WaveOperators.Dollard.scatteringSpace_eq`, `QM.WaveOperators.Dollard.scatteringSpace_eq_ac`, `QM.WaveOperators.Dollard.ranges_equal`, `QM.WaveOperators.Dollard.S_unitary`, `QM.WaveOperators.Dollard.S_reconstruct`, `QM.WaveOperators.Dollard.repulsive_surjective`, `QM.WaveOperators.Dollard.surjective_iff`, `QM.WaveOperators.Dollard.PartialWave.orbital_ae`, `QM.WaveOperators.Dollard.PartialWave.orbital_eigen`, `QM.WaveOperators.Dollard.PartialWave.orbital_domain`, `QM.WaveOperators.Dollard.PartialWave.weighted_ae`, `QM.WaveOperators.Dollard.PartialWave.orbital_iff`, `QM.WaveOperators.Dollard.PartialWave.weighted_iff`, `QM.WaveOperators.Dollard.PartialWave.resolvent_orbital`, `QM.WaveOperators.Dollard.PartialWave.resolvent_mem_iff`, `QM.WaveOperators.Dollard.PartialWave.free_resolvent_mem_iff`, `QM.WaveOperators.Dollard.PartialWave.closed`, `QM.WaveOperators.Dollard.PartialWave.weighted_mem`, `QM.WaveOperators.Dollard.PartialWave.powers`, `QM.WaveOperators.Dollard.PartialWave.orbital_mem`, `QM.WaveOperators.Dollard.PartialWave.invariant`, `QM.WaveOperators.Dollard.PartialWave.free_invariant`, `QM.WaveOperators.Dollard.PartialWave.cyclic_of_step`, `QM.WaveOperators.Dollard.PartialWave.cyclic`, `QM.WaveOperators.Dollard.PartialWave.free_cyclic`, `QM.WaveOperators.Dollard.PartialWave.wave_mem`, `QM.WaveOperators.Dollard.PartialWave.event_mem`, `QM.WaveOperators.Dollard.PartialWave.orbital_envelope`, `QM.WaveOperators.Dollard.PartialWave.dominates`, `QM.WaveOperators.Dollard.PartialWave.continuum_dominated`, `QM.WaveOperators.Dollard.PartialWave.continuum_mem`, `QM.WaveOperators.Dollard.PartialWave.total`, `QM.Spectral.resolventSpan_le_eventSpan`, `QM.Spectral.eventSpan_approximate`, `QM.Spectral.eventSpan_window`, `QM.Spectral.eventSpan_inner_zero`, `QM.Spectral.event_cyclic_zero`, `QM.Spectral.resolvent_cyclic_mem`

### scattering.velocity_limit · Asymptotic velocity statistics

For any normalized initial state the distribution of position divided by signed time converges weakly to the velocity law of the free asymptote plus a mass at zero equal to the bound-state weight. Convergence on every measurable set holds exactly when the bound component vanishes.

Three-dimensional Coulomb dynamics with either sign of the coupling. The passage motivates asymptotic measurements. The zero-velocity atom, setwise criterion and detector limits follow from the complete wave operators and spatial estimates in Lean.

[TBT, ch13_Coulomb.tex, lines 152–158](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L152-L158)

`QM.WaveOperators.Dollard.norm_back`, `QM.WaveOperators.Dollard.velocity_mass`, `QM.WaveOperators.Dollard.continuum_asymptote`, `QM.WaveOperators.Dollard.S_back`, `QM.WaveOperators.Dollard.S_norm`, `QM.WaveOperators.Dollard.energyS_unitary`, `QM.WaveOperators.Dollard.S_probability`, `QM.WaveOperators.Dollard.S_flight_uniform`, `QM.WaveOperators.Dollard.S_flight`, `QM.WaveOperators.Dollard.S_velocity_strong`, `QM.WaveOperators.Dollard.aperture_bound`, `QM.WaveOperators.Dollard.aperture_continuum`, `QM.WaveOperators.Dollard.aperture_strong`, `QM.WaveOperators.Dollard.aperture_weight`, `QM.WaveOperators.Dollard.ionization`, `QM.WaveOperators.Dollard.gated_strong`, `QM.WaveOperators.Dollard.gated_flight`, `QM.WaveOperators.Dollard.flightMeasure_real`, `QM.WaveOperators.Dollard.terminalMeasure_mem`, `QM.WaveOperators.Dollard.terminalMeasure_notMem`, `QM.WaveOperators.Dollard.flightMeasure_mass`, `QM.WaveOperators.Dollard.terminalMeasure_mass`, `QM.WaveOperators.Dollard.flightMeasure_zero`, `QM.WaveOperators.Dollard.terminalMeasure_zero`, `QM.WaveOperators.Dollard.setwise_iff`, `QM.WaveOperators.Dollard.sublinear_sqrt`, `QM.WaveOperators.Dollard.inner_event`, `QM.WaveOperators.Dollard.outside_event`, `QM.WaveOperators.Dollard.outside_limit`, `QM.WaveOperators.Dollard.inside_limit`, `QM.WaveOperators.Dollard.event_limit`, `QM.WaveOperators.Dollard.flight_limsup`, `QM.WaveOperators.Dollard.weak_flight`, `QM.WaveOperators.Dollard.velocityLimit_zero`

### scattering.partial_phases · Coulomb phases in angular channels

On every harmonic channel the physical Coulomb scattering operator acts by a unimodular multiplier in Fourier space. With the stationary comparison log(4E|t|/ℏ) the multiplier is Γ(ℓ+1+iη)/Γ(ℓ+1−iη). Using log|t| adds the common factor exp(−2iη log(4E/ℏ)). The sectors give a complete Hilbert direct sum, so the stationary multiplier formula extends to arbitrary L² packets with convergence in norm.

Three-dimensional Coulomb potential −k/r with real k. The source gives the stationary phase. Lean identifies it with time-dependent wave operators by comparing Laplace packets. Fourier identities hold almost everywhere for each packet in the indicated channel.

[TBT, ch13_Coulomb.tex, lines 383–389](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L383-L389)

`QM.WaveOperators.Channel.BorelMultiplier.square`, `QM.WaveOperators.Channel.BorelMultiplier.coord_ae`, `QM.WaveOperators.Channel.BorelMultiplier.l2sq`, `QM.WaveOperators.Channel.BorelMultiplier.coord_dist`, `QM.WaveOperators.Channel.BorelMultiplier.isometry`, `QM.WaveOperators.Channel.BorelMultiplier.event_norm`, `QM.WaveOperators.Channel.BorelMultiplier.approximate`, `QM.WaveOperators.Channel.BorelMultiplier.coord_limit`, `QM.WaveOperators.Channel.BorelMultiplier.event_coord`, `QM.WaveOperators.Channel.BorelMultiplier.unit_coord`, `QM.WaveOperators.Channel.BorelMultiplier.exists_phase_on_vector`, `QM.WaveOperators.Channel.BorelMultiplier.commutes`, `QM.WaveOperators.Channel.BorelMultiplier.product_mem`, `QM.WaveOperators.Channel.BorelMultiplier.multiply_ae`, `QM.WaveOperators.Channel.phase_on_cyclic`, `QM.WaveOperators.Channel.orthogonal_invariant`, `QM.WaveOperators.Particle.free_multiplier_expectation`, `QM.WaveOperators.Particle.fourier_multiplier`, `QM.WaveOperators.Particle.fourier_multiplier_ae`, `QM.WaveOperators.Dollard.PartialWave.wave_orthogonal`, `QM.WaveOperators.Dollard.PartialWave.back_mem`, `QM.WaveOperators.Dollard.PartialWave.S_mem`, `QM.WaveOperators.Dollard.PartialWave.phase_exists`, `QM.WaveOperators.Dollard.PartialWave.phase_fourier`, `QM.WaveOperators.Dollard.PartialWave.momentum_invariant`, `QM.WaveOperators.Dollard.PartialWave.velocityLaw_invariant`, `QM.WaveOperators.Dollard.kineticCoeff_pos`, `QM.WaveOperators.Dollard.waveNumber_pos`, `QM.WaveOperators.Dollard.waveNumber_continuous`, `QM.WaveOperators.Dollard.sommerfeld_eq`, `QM.WaveOperators.Dollard.sommerfeld_measurable`, `QM.WaveOperators.Dollard.sommerfeld_continuousAt`, `QM.WaveOperators.Dollard.radialSpeed_pos`, `QM.WaveOperators.Dollard.energy_waveNumber`, `QM.WaveOperators.Dollard.velocity_waveNumber`, `QM.WaveOperators.Dollard.symbol_waveNumber`, `QM.WaveOperators.Dollard.logarithm_scale`, `QM.WaveOperators.Dollard.stationary_continuous`, `QM.WaveOperators.Dollard.numberOfEnergy_eq`, `QM.WaveOperators.Dollard.partialPhase_norm`, `QM.WaveOperators.Dollard.partialPhase_measurable`, `QM.Rutherford.gamma_conjugate`, `QM.Rutherford.partialS_norm`, `QM.Rutherford.partialS_succ`, `QM.WaveOperators.Dollard.Laplace.compare_decode`, `QM.WaveOperators.Dollard.Laplace.decode_limit`, `QM.WaveOperators.Dollard.Laplace.free_phase`, `QM.WaveOperators.Dollard.Laplace.interacting_phase`, `QM.WaveOperators.Dollard.Laplace.spectral_tendsto`, `QM.WaveOperators.Dollard.Laplace.decode_ae`, `QM.WaveOperators.Dollard.Laplace.distorted_ae`, `QM.WaveOperators.Dollard.Laplace.free_factor`, `QM.WaveOperators.Dollard.Laplace.free_majorant`, `QM.WaveOperators.Dollard.Laplace.match_band`, `QM.WaveOperators.Dollard.Laplace.jump_ne`, `QM.WaveOperators.Dollard.Laplace.near_free`, `QM.WaveOperators.Dollard.Laplace.far_free`, `QM.WaveOperators.Dollard.Laplace.near_atom`, `QM.WaveOperators.Dollard.Laplace.far_atom`, `QM.WaveOperators.Dollard.Laplace.residue_jump`, `QM.WaveOperators.Dollard.Laplace.edge_log_sum`, `QM.WaveOperators.Dollard.Laplace.branch_relation`, `QM.WaveOperators.Dollard.Laplace.jump_relation`, `QM.WaveOperators.Dollard.Laplace.amplitude_jump`, `QM.WaveOperators.Dollard.Laplace.distorted_relation`, `QM.WaveOperators.Dollard.PartialWave.S_eq`, `QM.WaveOperators.Dollard.PartialWave.S_fourier`, `QM.WaveOperators.Dollard.PartialWave.S_fourier_explicit`, `QM.WaveOperators.Dollard.scaleSymbol_measurable`, `QM.WaveOperators.Dollard.scaleShift_ae`, `QM.WaveOperators.Dollard.scaleShift_velocityLaw`, `QM.WaveOperators.Dollard.energyShift_measurable`, `QM.WaveOperators.Dollard.energyShift_eq`, `QM.WaveOperators.Dollard.scaleShift_function`, `QM.WaveOperators.Dollard.PartialWave.scaleShift_mem`, `QM.WaveOperators.Dollard.scaled_phase`, `QM.WaveOperators.Dollard.scaledReference_frequency`, `QM.WaveOperators.Dollard.scaledWave_converges`, `QM.WaveOperators.Dollard.scaledWave_range`, `QM.WaveOperators.Dollard.scaledWave_flight`, `QM.WaveOperators.Dollard.scaledS_apply`, `QM.WaveOperators.Dollard.scaledS_unitary`, `QM.WaveOperators.Dollard.scaledS_reconstruct`, `QM.WaveOperators.Dollard.scaledS_two`, `QM.WaveOperators.Dollard.scaled_phase_shift`, `QM.WaveOperators.Dollard.PartialWave.scaledS_fourier`, `QM.WaveOperators.Dollard.PartialWave.energyS_fourier`, `QM.WaveOperators.Dollard.PartialWave.stationaryS_fourier`, `QM.WaveOperators.Dollard.PartialWave.scaleShift_commutes`, `QM.WaveOperators.Dollard.S_scaleShift`, `QM.WaveOperators.Dollard.scaledS_phase`, `QM.WaveOperators.Dollard.scaledS_velocityLaw`, `QM.WaveOperators.Dollard.stationaryS_unitary`, `QM.WaveOperators.Dollard.stationaryS_flight`, `QM.WaveOperators.Radial.op_ae`, `QM.WaveOperators.Radial.expectation`, `QM.WaveOperators.Radial.charFun_eq`, `QM.WaveOperators.Radial.char_adjoint`, `QM.WaveOperators.Radial.law_eq`, `QM.WaveOperators.Radial.bounded_orthogonal`, `QM.WaveOperators.Radial.truncate_tendsto`, `QM.WaveOperators.Radial.orthogonal`, `QM.WaveOperators.Radial.mem_of_character`, `QM.WaveOperators.Dollard.PartialWave.frequencyCharacter_eq`, `QM.WaveOperators.Dollard.PartialWave.frequency_mem`, `QM.WaveOperators.Dollard.PartialWave.source_mem`, `QM.WaveOperators.Dollard.PartialWave.character_source`, `QM.WaveOperators.Dollard.PartialWave.weighted_cyclic`, `QM.WaveOperators.Dollard.PartialWave.radial_mem`, `QM.WaveOperators.Dollard.PartialWave.packet_mem`, `QM.WaveOperators.Dollard.PartialWave.radialPart_measurable`, `QM.WaveOperators.Dollard.PartialWave.weighted_radial`, `QM.WaveOperators.Dollard.PartialWave.kernel_orthogonal`, `QM.WaveOperators.Dollard.PartialWave.packet_character`, `QM.WaveOperators.Dollard.PartialWave.space_le_of_packet`, `QM.WaveOperators.Dollard.PartialWave.packet_atom_eq`, `QM.WaveOperators.Dollard.PartialWave.space_independent`, `QM.WaveOperators.Dollard.PartialWave.radial_operator`, `QM.WaveOperators.Dollard.PartialWave.chirp_mem`, `QM.WaveOperators.Dollard.PartialWave.chirp_mem_iff`, `QM.WaveOperators.Dollard.PartialWave.free_mem`, `QM.WaveOperators.Dollard.PartialWave.free_mem_iff`, `QM.WaveOperators.Dollard.PartialWave.fourier_mem_iff`, `QM.WaveOperators.Dollard.PartialWave.inverse_mem_iff`, `QM.WaveOperators.Dollard.PartialWave.radial_frequency_mem`, `QM.WaveOperators.Dollard.PartialWave.quotient_symmetric`, `QM.WaveOperators.Dollard.PartialWave.common_coupling`, `QM.WaveOperators.Dollard.PartialWave.inner_exponential`, `QM.WaveOperators.Dollard.PartialWave.packet_orthogonal`, `QM.WaveOperators.Dollard.PartialWave.distinct_orthogonal`, `QM.WaveOperators.Dollard.Angular.closed`, `QM.WaveOperators.Dollard.Angular.space_le`, `QM.WaveOperators.Dollard.Angular.sector_le`, `QM.WaveOperators.Dollard.Angular.independent`, `QM.WaveOperators.Dollard.Angular.orthogonal`, `QM.WaveOperators.Dollard.Angular.total`, `QM.WaveOperators.Dollard.Angular.hilbertSum`, `QM.WaveOperators.Dollard.Angular.component_apply`, `QM.WaveOperators.Dollard.Angular.component_mem`, `QM.WaveOperators.Dollard.Angular.expansion`, `QM.WaveOperators.Dollard.Angular.parseval`, `QM.WaveOperators.Dollard.Angular.component_sector`, `QM.WaveOperators.Dollard.Angular.component_unique`, `QM.WaveOperators.Dollard.Angular.component_independent`, `QM.WaveOperators.Dollard.Angular.invariant`, `QM.WaveOperators.Dollard.Angular.component_map`, `QM.WaveOperators.Dollard.Angular.fourier_mem`, `QM.WaveOperators.Dollard.Angular.inverse_mem`, `QM.WaveOperators.Dollard.Angular.component_fourier`, `QM.WaveOperators.Dollard.Angular.stationaryS_mem`, `QM.WaveOperators.Dollard.Angular.component_stationaryS`, `QM.WaveOperators.Dollard.Angular.stationaryS_norm`, `QM.WaveOperators.Dollard.Angular.angular_probability`, `QM.WaveOperators.Dollard.Angular.stationaryS_sector`, `QM.WaveOperators.Dollard.Angular.stationaryS_fourier`, `QM.WaveOperators.Dollard.Angular.scattered_expansion`, `QM.WaveOperators.Dollard.Angular.finite_packet`

### scattering.coulomb_moments · Meaning of the Coulomb partial-wave expansion

For the shifted Legendre test of order ℓ with u=(1−cos θ)/2, the regularized amplitude has moment (Sℓ−1)/(2iρ) against du. Subtracting the value at u=0 permits an integrable limit and gives the ordinary amplitude away from the forward direction.

Positive wave number ρ. The source displays the formal expansion. The boundary limit in Lean approaches s=−iη through positive real parts and proves the moments individually. It gives no ordinary pointwise convergence claim for the original infinite series.

[TBT, ch13_Coulomb.tex, lines 418–426](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L418-L426)

`QM.Rutherford.upper_re`, `QM.Rutherford.lower_re`, `QM.Rutherford.gamma_conjugate`, `QM.Rutherford.partialS_norm`, `QM.Rutherford.partialS_ne_zero`, `QM.Rutherford.partialS_zero`, `QM.Rutherford.partialS_neg`, `QM.Rutherford.partialS_succ`, `QM.Rutherford.coefficient_eq`, `QM.Rutherford.coefficient_zero`, `QM.Rutherford.coefficient_next`, `QM.Rutherford.angular_eq`, `QM.Rutherford.angular_forward`, `QM.Rutherford.angular_backward`, `QM.Rutherford.coefficient_sum`, `QM.Rutherford.coefficient_step`, `QM.Rutherford.weight_zero`, `QM.Rutherford.shifted_ne`, `QM.Rutherford.weight_mul`, `QM.Rutherford.moment_zero`, `QM.Rutherford.weighted_step`, `QM.Rutherford.moment_range`, `QM.Rutherford.moment_recurrence`, `QM.Rutherford.phase_moment`, `QM.Rutherford.subtracted_sum`, `QM.Rutherford.term_integrable`, `QM.Rutherford.subtracted_integrable`, `QM.Rutherford.term_integral`, `QM.Rutherford.finitePart_angular`, `QM.Rutherford.kernel_integrable`, `QM.Rutherford.kernel_integral`, `QM.Rutherford.angular_integrable`, `QM.Rutherford.ordinary_moment`, `QM.Rutherford.weight_continuousAt`, `QM.Rutherford.moment_continuousAt`, `QM.Rutherford.moment_boundary`, `QM.Rutherford.action_angular`, `QM.Rutherford.action_boundary`, `QM.Rutherford.action_split`, `QM.Rutherford.off_forward`, `QM.Rutherford.amplitude_integrable`, `QM.Rutherford.amplitude_eq`, `QM.Rutherford.scaled_angular`, `QM.Rutherford.scaled_off_forward`, `QM.Rutherford.differential_invariant`, `QM.Rutherford.offsetPhase_norm`, `QM.Rutherford.partial_phase_angular`, `QM.Rutherford.moment_eq`, `QM.Rutherford.kernel_integrable_sub`, `QM.Rutherford.moment_split`, `QM.Rutherford.kernel_differential`, `QM.Rutherford.scattering_angular`, `QM.Rutherford.scattering_rutherford`, `QM.Rutherford.kernel_acceptance`, `QM.Rutherford.stationary_angular`, `QM.Rutherford.stationary_boundary`

### scattering.rutherford · Rutherford angular distribution

The squared modulus of the stationary Coulomb amplitude is η²/(4ρ² sin⁴(θ/2)), equivalently (k/(4E))²/sin⁴(θ/2) for the potential −k/r. A common unit phase changes no nonforward cross section. Knowing the subtracted moments at all angular orders determines both the forward constant and the angular kernel almost everywhere among functions with integrable u times the kernel. For continuous representatives the result holds at every nonzero deflection.

Positive wave number ρ and deflection angle in (0,π]. The source uses k for the wave number. The kernel is identified through subtracted moments of the exact time-dependent scattering operator. A separate beam-flux limit is outside this result.

[TBT, ch13_Coulomb.tex, lines 275–303](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L275-L303)

`QM.Rutherford.phase_power_norm`, `QM.Rutherford.amplitude_norm`, `QM.Rutherford.differential_eq`, `QM.Rutherford.sign_invariant`, `QM.Rutherford.shiftAngle_eq`, `QM.Rutherford.shiftAngle_pos`, `QM.Rutherford.rutherford`, `QM.Rutherford.rutherford_energy`, `QM.Rutherford.atomic_differential`, `QM.Rutherford.kernel_differential`, `QM.Rutherford.scattering_angular`, `QM.Rutherford.scattering_rutherford`, `QM.Rutherford.power_integrable`, `QM.Rutherford.test_integrable`, `QM.Rutherford.polynomial_zero`, `QM.Rutherford.continuous_test_zero`, `QM.Rutherford.power_moment_unique`, `QM.Rutherford.subtest_expansion`, `QM.Rutherford.coefficient_diag`, `QM.Rutherford.subtest_integrable`, `QM.Rutherford.subtest_integral`, `QM.Rutherford.subtest_complete`, `QM.Rutherford.subtracted_unique`, `QM.Rutherford.weighted_integrable`, `QM.Rutherford.kernel_weighted`, `QM.Rutherford.kernel_continuous`, `QM.Rutherford.kernel_represents`, `QM.Rutherford.kernel_unique`, `QM.Rutherford.unique_differential`

### scattering.aperture · Forward divergence and finite detector acceptance

For azimuthal coverage 2π and polar angles from α to β the acceptance integral is πη²/ρ² times the difference of the inverse squared half-angle sines. At nonzero coupling it diverges as α decreases to zero.

Wave number ρ > 0 and 0 < α ≤ β ≤ π. The exact finite interval integral is an independent calculation including the solid-angle Jacobian. The divergent limit does not describe the norm of a normalized packet.

[TBT, ch13_Coulomb.tex, lines 315–322](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L315-L322)

`QM.Rutherford.shiftAngle_deriv`, `QM.Rutherford.ring_deriv`, `QM.Rutherford.annulus_integrable`, `QM.Rutherford.annulus_eq`, `QM.Rutherford.shiftAngle_right`, `QM.Rutherford.annulus_diverges`, `QM.Rutherford.kernel_acceptance`

### scattering.angular_detectors · Angular truncation and finite-time Coulomb detectors

The outgoing probabilities are limits of integrals of the squared modulus of the coherent finite angular sum. For any given L² packet and tolerance, one time threshold and one cutoff threshold suffice for every measurable velocity aperture simultaneously. Positive integer angular Sobolev order s also gives absolute convergence almost everywhere and a cutoff error of order (N+1)⁻ˢ.

Three-dimensional Coulomb pair with the stationary phase convention. Normalize the incoming packet for probabilities. The source gives the Coulomb phase shift σℓ = arg Γ(ℓ+1+iη). The Gamma ratio in QM.Rutherford.partialS represents exp(2iσℓ). The packet convergence and finite-time detector estimates are derived here.

[TBT, ch13_Coulomb.tex, lines 383–389](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L383-L389)

`QM.WaveOperators.Dollard.Angular.cutoff_tendsto`, `QM.WaveOperators.Dollard.Angular.component_cutoff`, `QM.WaveOperators.Dollard.Angular.cutoff_pythagoras`, `QM.WaveOperators.Dollard.Angular.cutoff_le`, `QM.WaveOperators.Dollard.Angular.cutoff_commutes`, `QM.WaveOperators.Dollard.Angular.sobolev_zero`, `QM.WaveOperators.Dollard.Angular.sobolev_stationaryS`, `QM.WaveOperators.Dollard.Angular.moment_stationaryS`, `QM.WaveOperators.Dollard.Angular.moment_nonneg`, `QM.WaveOperators.Dollard.Angular.cutoff_error_sq`, `QM.WaveOperators.Dollard.Angular.cutoff_error`, `QM.WaveOperators.Dollard.Angular.sobolev_mono`, `QM.WaveOperators.Dollard.Angular.absolute`, `QM.WaveOperators.Dollard.Angular.expansion_ae`, `QM.WaveOperators.Dollard.Angular.sobolev_fourier`, `QM.WaveOperators.Dollard.Angular.scattered_ae`, `QM.WaveOperators.Dollard.Angular.scattered_absolute_ae`, `QM.WaveOperators.Dollard.Angular.readout_total`, `QM.WaveOperators.Dollard.Angular.finite_readout`, `QM.WaveOperators.Dollard.Angular.sobolev_readout`, `QM.WaveOperators.Dollard.Angular.truncated_eq`, `QM.WaveOperators.Dollard.Angular.truncated_error`, `QM.WaveOperators.Dollard.Angular.truncated_sobolev_error`, `QM.WaveOperators.Dollard.Angular.truncated_uniform`, `QM.WaveOperators.Dollard.Angular.observation_uniform`, `QM.WaveOperators.Dollard.Angular.observation_approximation`

## Identical

### identical.exclusion · generalization

An antisymmetric amplitude changes by the permutation sign, so its squared magnitude is invariant. If two particle labels coincide, the amplitude vanishes. A product with every particle in the same orbital is symmetric.

Take a finite number of particles and complex amplitudes. Each one-particle label includes all internal degrees of freedom such as spin. For finite label spaces and at least two particles the symmetric and antisymmetric sectors are orthogonal.

[QuadriviumPress, ch-11-identical-particles.md, lines 165–199](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-11-identical-particles.md#L165-L199)

`QM.Identical.Fermionic.probability_invariant`, `QM.Identical.exclusion`, `QM.Identical.condensate`, `QM.Identical.sectors_orthogonal`

### identical.slater · consequence

The Slater determinant with prefactor 1/√(N!) is antisymmetric and vanishes for repeated orbitals. Its overlap with another Slater determinant equals the determinant of the one-particle overlap matrix. Orthonormal orbitals give a unit vector.

Use finitely many particles. Overlaps and normalization use finite one-particle label spaces with counting measure. The source places orbitals in columns. Transposing the matrix in Lean leaves its determinant unchanged.

[QuadriviumPress, ch-11-identical-particles.md, lines 364–381](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-11-identical-particles.md#L364-L381)

`QM.Identical.normalizer_factorial`, `QM.Identical.slater_fermionic`, `QM.Identical.repeated_orbitals`, `QM.Identical.slater_overlap`, `QM.Identical.slater_normalized`, `QM.Identical.fermionState_unit`

### identical.fock · finite Fock representation

For m ordered fermion modes the occupation basis has 2ᵐ elements. Signed creation and annihilation are adjoints and obey the canonical anticommutation relations. The number operator resolves into orthogonal sectors of dimensions binomial(m,k).

Take a finite totally ordered set of modes. The ladder sign counts occupied modes strictly preceding the mode acted on. The sector count is a consequence of the occupation construction.

[T. Guaita, 2401.10077.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2401.10077.html) · [arXiv 2401.10077v3](https://arxiv.org/abs/2401.10077v3) · [#S2.p1.18](https://arxiv.org/html/2401.10077v3#S2.p1.18) · [#S2.p2.1](https://arxiv.org/html/2401.10077v3#S2.p2.1) · [#S2.p2.2](https://arxiv.org/html/2401.10077v3#S2.p2.2)

`QM.Fermion.dimension`, `QM.Fermion.ket_orthonormal`, `QM.Fermion.prepare_basis`, `QM.Fermion.ladder_adjoint`, `QM.Fermion.car_create`, `QM.Fermion.car_annihilate`, `QM.Fermion.car_mixed`, `QM.Fermion.number_eigenvalue_iff`, `QM.Fermion.number_spectral`, `QM.Fermion.sector_dimension`, `QM.Fermion.sector_probabilities`

### identical.majorana · normalization check

The relation {cⱼ,cₖ} = 2δⱼₖI implies cⱼ² = I. The indexed HTML displays this anticommutator in equation (93) and a doubled square in (94). In the finite representation the Majorana operators are Hermitian unitaries and their squares cannot equal 2I.

The implication uses only the anticommutator at equal indices. Changing the sign of the second Majorana changes neither square. The discrepancy concerns this pinned rendering. The PDF and other versions were not compared.

[N. Khatri, S. Zohren and G. Matos, 2506.22310.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2506.22310.html) · [arXiv 2506.22310v1](https://arxiv.org/abs/2506.22310v1) · [#Pt0.A5.EGx56](https://arxiv.org/html/2506.22310v1#Pt0.A5.EGx56) · [#Pt0.A5.EGx56, passage 2](https://arxiv.org/html/2506.22310v1#Pt0.A5.EGx56) · [#Pt0.A5.EGx57](https://arxiv.org/html/2506.22310v1#Pt0.A5.EGx57) · [#Pt0.A5.EGx57, passage 2](https://arxiv.org/html/2506.22310v1#Pt0.A5.EGx57)

`QM.Fermion.square_of_self_anticommutator`, `QM.Fermion.majorana_car`, `QM.Fermion.majorana_square`, `QM.Fermion.majorana_not_double`, `QM.Fermion.majorana_unitary`, `QM.Fermion.majorana_parity`

### identical.sectors · one mode and many particles

An occupation test has success probability ‖aᵢψ‖² and vacancy probability ‖aᵢ†ψ‖². Building a state from n orbitals gives overlap equal to the determinant of the orbital overlaps. This agrees with the normalized first-quantized Slater construction. Repetition of an orbital gives zero.

Occupation probabilities use a unit input. The overlap identity allows arbitrary complex orbitals, including linearly dependent families. Orthonormal orbitals give a unit vector. The comparison accounts for the factor 1/√(n!) in the particle-labelled basis.

[QuadriviumPress, ch-11-identical-particles.md, lines 362–438](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-11-identical-particles.md#L362-L438)

`QM.Fermion.occupation_probability`, `QM.Fermion.occupation_repeat`, `QM.Fermion.creation_weight`, `QM.Fermion.annihilation_weight`, `QM.Fermion.orbital_car`, `QM.Fermion.orbital_exclusion`, `QM.Fermion.slater_overlap`, `QM.Fermion.slater_normalized`, `QM.Fermion.slater_repeated`, `QM.Fermion.slater_first_quantized`, `QM.Fermion.slater_first_quantized_amplitude`

### identical.hopping · two-site transport

With hopping strength ℏg, a single occupied endpoint transfers to the other with probability sin²(gt). The initial site remains occupied with probability cos²(gt). An empty pair and a fully occupied pair remain stationary.

Keep one edge in equation (10), set −J = ℏg and omit the on-site potential. The sites are distinct and spectator occupations are arbitrary. The ordering sign appears in the amplitude and cancels in the probability.

[E. Cruz, D. S. Wild, M. C. Bañuls and J. I. Cirac, 2505.05411.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2505.05411.html) · [arXiv 2505.05411v1](https://arxiv.org/abs/2505.05411v1) · [#S0.E10](https://arxiv.org/html/2505.05411v1#S0.E10)

`QM.Fermion.hopping_cubic`, `QM.Fermion.number_conserved`, `QM.Fermion.evolve_filled`, `QM.Fermion.evolve_empty`, `QM.Fermion.evolve_single`, `QM.Fermion.departure_probability`, `QM.Fermion.arrival_probability`

### identical.orbital_flow · determinant dynamics

A number-conserving one-body Hamiltonian lifted to Fock space evolves every orbital in a Slater product by the one-particle propagator. The amplitude between two ordered occupation configurations is the corresponding minor of that propagator.

The passage discusses occupation amplitudes for number-conserving Gaussian states. The derivation here treats explicit Slater products on finitely many modes. Use equally sized increasing input and output lists and a self-adjoint one-body Hamiltonian for normalized probabilities.

[G. Waite et al., 2509.25815.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2509.25815.html) · [arXiv 2509.25815v2](https://arxiv.org/abs/2509.25815v2) · [#A5.SS1.SSS4.6.p2.12](https://arxiv.org/html/2509.25815v2#A5.SS1.SSS4.6.p2.12)

`QM.Fermion.slater_amplitude`, `QM.Fermion.dGamma_oneParticle`, `QM.Fermion.dGamma_commutator`, `QM.Fermion.dGamma_sector_conserved`, `QM.Fermion.evolve_slater`, `QM.Fermion.transition_amplitude`, `QM.Fermion.transition_normalized`

## Hydrogen

### hydrogen.levels · prediction

Each positive principal quantum number N admits a normalized bound state with energy −Ry/N². Its energy distribution remains a point mass at this value for all time.

Use the attractive spinless Coulomb model in three dimensions, with Physlib’s fixed ℏ and no relativistic corrections. The Lean index n starts at zero, so N = n + 1. The operator argument establishes essential self-adjointness before using the closure as the Hamiltonian.

[QuadriviumPress, ch-08-three-dimensional-wave-mechanics.md, lines 382–415](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-08-three-dimensional-wave-mechanics.md#L382-L415)

`QM.Coulomb.essentially_self_adjoint`, `QM.Coulomb.closure_self_adjoint`, `QM.Coulomb.energy_formula`, `QM.Coulomb.energy_negative`, `QM.Coulomb.sharp_spectrum_line`

### hydrogen.minimum · strengthening

The lowest real spectral value of the closed Coulomb Hamiltonian and the minimum expectation over normalized domain vectors are both −Ry. This includes a lower bound on the continuous spectrum.

Use positive mass, attractive coupling and the spinless three-dimensional model. The displayed textbook energies motivate the candidate minimum. A separate quadratic form inequality on the Schwartz core and a graph closure argument exclude smaller spectral values.

[QuadriviumPress, ch-08-three-dimensional-wave-mechanics.md, lines 382–415](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-08-three-dimensional-wave-mechanics.md#L382-L415)

`QM.Coulomb.coulomb_form_estimate`, `QM.Coulomb.lower_bound`, `QM.Coulomb.ground_variational`, `QM.Coulomb.ground_spectrum`

### hydrogen.orbital_count · exact degeneracy

At principal quantum number N the full eigenspace is the complex span of the explicit orbital modes and has dimension N². Its time evolution is a common phase. The ground state is simple.

This is the attractive three-dimensional point-nucleus Coulomb Hamiltonian without spin. The construction supplies a lower bound, and fixed-energy completeness rules out a nonzero orthogonal remainder.

[QuadriviumPress, ch-08-three-dimensional-wave-mechanics.md, lines 559–571](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-08-three-dimensional-wave-mechanics.md#L559-L571)

`QM.Coulomb.bound_subspace`, `QM.Coulomb.stationary_subspace`, `QM.Coulomb.levels_orthogonal`, `QM.Coulomb.no_hidden_state`, `QM.Coulomb.eigenspace_eq_modes`, `QM.Coulomb.multiplicity`, `QM.Coulomb.eigenspace_finite`, `QM.Coulomb.ground_simple`

### hydrogen.domain · singular operator domain

The closed three-dimensional Coulomb Hamiltonian has exactly the closed free kinetic domain. On that domain both the kinetic and potential terms are square-integrable and their sum is the Hamiltonian.

The source gives the singular potential. The operator statements are separate domain results for a point nucleus of fixed coupling and a positive mass. The Schwartz core is closed in graph norm to define the physical operator.

[C. Grosche, hep-th-9302097.tex, lines 5245–5255](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5245-L5255) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Coulomb.essentially_self_adjoint`, `QM.Coulomb.domain_eq_kinetic`, `QM.Coulomb.core_sequence`, `QM.Coulomb.separate_terms`, `QM.Coulomb.hamiltonian_eq_sum`

### hydrogen.virial · virial theorem

For any normalized eigenvector of the attractive Coulomb Hamiltonian, the kinetic and potential expectations are −E and 2E. Within the eigenspace all potential matrix elements are 2E times the corresponding overlaps.

Use the self-adjoint closure in three spatial dimensions. Strong continuity of spatial dilations and the finite-scale identity suffice even if the vector does not have a derivative under dilation.

[QuadriviumPress, ch-08-three-dimensional-wave-mechanics.md, lines 451–468](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-08-three-dimensional-wave-mechanics.md#L451-L468)

`QM.Coulomb.dilation_limit`, `QM.Coulomb.dilated_hamiltonian`, `QM.Coulomb.virial_pair`, `QM.Coulomb.virial_potential`, `QM.Coulomb.virial`, `QM.Coulomb.potential_negative`, `QM.Coulomb.eigenvalue_negative`

### hydrogen.quantization · exact point spectrum

Every square-integrable eigenstate has a unique principal quantum number N ≥ 1 and energy −mk²/(2ℏ²N²). Every such level occurs.

Set k = Ze² > 0. The source states the energies. The Lean proof uses different auxiliary couplings at one negative energy, completeness of the resulting family, and strict negativity of the physical potential.

[C. Grosche, hep-th-9302097.tex, lines 5564–5566](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5564-L5566) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Coulomb.sturm_scale`, `QM.Coulomb.sturm_energy`, `QM.Coulomb.recouple_orthogonal`, `QM.Coulomb.no_hidden_state`, `QM.Coulomb.quantization`, `QM.Coulomb.point_iff`, `QM.Coulomb.point_spectrum`

### hydrogen.sturmian · completeness at a fixed exponential scale

The Laguerre and harmonic-polynomial modes form a total family in L² when the coupling varies with the principal number to hold the exponential scale fixed.

The cited expression specifies the mode shapes. The totality statement varies the atom with the index. The bound modes of a single atom span only its bound sector.

[C. Grosche, hep-th-9302097.tex, lines 5568–5581](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5568-L5581) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Coulomb.fischer`, `QM.Coulomb.directional_power`, `QM.Coulomb.radial_triangular`, `QM.Coulomb.radialPower_mem`, `QM.Coulomb.homogeneous_mem`, `QM.Coulomb.directional_mem`, `QM.Coulomb.momentDensity_dimension`, `QM.Coulomb.sturmian_total`

### hydrogen.continuum · continuous spectrum

Every E ≥ 0 admits unit vectors with arbitrarily small norm of (H − E)ψ. No such E is an eigenvalue, so the continuous spectrum includes the whole nonnegative half-line.

The cited dispersion is for positive wave number. The proof includes the threshold by a wave packet at zero wave number. It uses k > 0 to exclude embedded eigenvalues. The spectral type within the continuous subspace is a separate question.

[C. Grosche, hep-th-9302097.tex, lines 5582–5593](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5582-L5593) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Coulomb.kineticValue_surjective`, `QM.Coulomb.packet_residual`, `QM.Coulomb.core_approximation`, `QM.Coulomb.approximate_energy`, `QM.Coulomb.nonnegative_spectrum`, `QM.Coulomb.not_eigenvalue`, `QM.Coulomb.nonnegative_continuous`, `QM.Coulomb.no_sharp_scattering_state`

### hydrogen.full_spectrum · spectral classification

The spectrum consists of precisely the levels −Ry/N² for positive integers N and the entire interval [0, ∞). Point spectrum is exactly the negative part. Continuous spectrum is exactly the nonnegative part.

Take the spinless three-dimensional self-adjoint Coulomb closure with positive mass and attractive coupling. The cited passage gives the two energy formulas. Closed range below zero is a separate operator argument. This classification makes no assertion of absolute continuity.

[C. Grosche, hep-th-9302097.tex, lines 5564–5593](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5564-L5593) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Coulomb.Compact.relative_kinetic`, `QM.Coulomb.negative_closed_range`, `QM.Coulomb.negative_not_continuous`, `QM.Coulomb.negative_spectrum_iff_point`, `QM.Coulomb.negative_spectrum`, `QM.Coulomb.full_spectrum`, `QM.Coulomb.rydberg_spectrum`, `QM.Coulomb.continuous_spectrum`, `QM.Coulomb.gap`, `QM.Coulomb.multiplicity`

### hydrogen.energy_filter · operational spectral resolution

For every input, the energy measure is the sum of Dirac masses at the bound levels with weights given by the squared norms of the level projections, plus a continuum with a Lebesgue density. Any open window around a nonnegative energy can have unit probability.

The text gives the discrete and continuum parameters. Lean separately proves absolute continuity by averaging the resolvent over dilations and controlling its integral on a complex rectangle. The attractive spinless result includes threshold zero. The continuum density is given as a Radon–Nikodym derivative.

[C. Grosche, hep-th-9302097.tex, lines 5564–5593](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5564-L5593) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Spectral.diagonal_event`, `QM.Spectral.fixed_singleton`, `QM.Spectral.ae_spectrum`, `QM.Spectral.prepare_window`, `QM.Coulomb.level_range`, `QM.Coulomb.level_rank`, `QM.Coulomb.bound_weight`, `QM.Coulomb.continuum_countable_zero`, `QM.Coulomb.continuum_window`, `QM.Coulomb.AC.pencil_equation`, `QM.Coulomb.AC.pencil_unit`, `QM.Coulomb.AC.contour_bound`, `QM.Coulomb.AC.density_integral`, `QM.Coulomb.AC.solve_equation`, `QM.Coulomb.AC.mixture_window`, `QM.Coulomb.AC.mixture_dominated`, `QM.Coulomb.AC.energy_dominated`, `QM.Coulomb.AC.positive_absolute_continuity`, `QM.Coulomb.continuum_absolute_continuity`, `QM.Coulomb.continuum_law`, `QM.Coulomb.discrete_law`, `QM.Coulomb.density_law`, `QM.Coulomb.spectral_decomposition`, `QM.Coulomb.null_energy_law`, `QM.Coulomb.full_ac_iff`

### hydrogen.recurrence · bound dynamics from the Rydberg spectrum

The bound component evolves as a norm-convergent sum over principal levels. For the first N levels the shortest positive common vector period is 2πℏ/Ry times lcm(1²,…,N²). These times diverge and return every bound component to its initial value in norm in the limit. Lean also derives the sharp lower limit 2‖P_c x‖² on late squared return distance and rules out approximate ray recurrence for every vector with a nonzero continuum component. The maximal late survival probability is the square of the bound probability. The time average is the sum of the squared probabilities of the principal shells, derived using Wiener’s theorem.

The source gives the energies. The recurrence and uniform truncation estimate are deductions from that spectrum. The finite-period minimality statement assumes N ≥ 1 and simultaneous return of all phases. It does not require every state to have the same minimal period.

[C. Grosche, hep-th-9302097.tex, lines 5564–5593](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5564-L5593) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Spectral.event_hasSum`, `QM.Spectral.partial_error`, `QM.Coulomb.bound_hasSum`, `QM.Coulomb.bound_evolution`, `QM.Coulomb.evolution_truncation`, `QM.Coulomb.phase_one_iff`, `QM.Coulomb.returnTime_le`, `QM.Coulomb.partialBound_return`, `QM.Coulomb.recurrence_probability`, `QM.Coulomb.returnTime_tendsto`, `QM.Coulomb.bound_recurrence`, `QM.Coulomb.arbitrarily_late_return`, `QM.Coulomb.continuum_weak_decay`, `QM.Coulomb.repulsive_weak_decay`, `QM.Coulomb.filter_weights`, `QM.Coulomb.project_orbit`, `QM.Coulomb.continuum_amplitude_decay`, `QM.Coulomb.return_error_split`, `QM.Coulomb.late_return_lower`, `QM.Coulomb.lateTime_tendsto`, `QM.Coulomb.late_bound_return`, `QM.Coulomb.late_return_limit`, `QM.Coulomb.return_liminf`, `QM.Coulomb.bound_iff_no_continuum`, `QM.Coulomb.ray_recurrence_iff`, `QM.Coulomb.weak_return`, `QM.Coulomb.survival_split`, `QM.Coulomb.survival_bound`, `QM.Coulomb.late_amplitude`, `QM.Coulomb.survival_limsup`, `QM.Coulomb.level_collision`, `QM.Coulomb.mean_survival`, `QM.Coulomb.repulsive_mean_survival`, `QM.Coulomb.geometric_survival`

### hydrogen.exact_return · when a wave packet returns exactly

A nonzero-time return up to a common phase is possible precisely when the state is supported on finitely many bound energies. In that case there is also a positive time with an exact vector return.

The source provides the energy parameters. The proof uses countability of an energy phase fibre and its finiteness in the bounded negative interval, as well as absence of atoms at all nonnegative energies.

[C. Grosche, hep-th-9302097.tex, lines 5564–5593](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5564-L5593) · [arXiv hep-th/9302097](https://arxiv.org/abs/hep-th/9302097)

`QM.Spectral.return_identity`, `QM.Spectral.return_iff`, `QM.Spectral.phase_fibre_countable`, `QM.Spectral.phase_fibre_finite`, `QM.Spectral.no_return_of_atomless`, `QM.Coulomb.finite_of_return`, `QM.Coulomb.vector_periodic_iff`, `QM.Coulomb.ray_periodic_iff`, `QM.Coulomb.periodic_is_bound`

### hydrogen.principal_numbers · energies and principal quantum numbers

Each principal number N ≥ 1 gives the energy −Ry/N². An arbitrary probability distribution on these numbers can be prepared by a unit vector. With a geometric distribution the state has arbitrarily close returns and no exact nonzero-time return.

Osborne gives the Coulomb energies. With k = Ze²/(4πε₀) and electron mass m, the Rydberg expression agrees with the displayed Bohr-radius convention. The preparation and recurrence results are deductions in the spinless model.

[T. J. Osborne, lec16.tex, lines 31–52](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec16.tex#L31-L52)

`QM.Coulomb.energy_formula`, `QM.Coulomb.point_spectrum`, `QM.Coulomb.multiplicity`, `QM.Coulomb.level_family`, `QM.Coulomb.packet_of_amplitudes`, `QM.Coulomb.prepare_law`, `QM.Coulomb.geometric_state`, `QM.Coulomb.recurrent_aperiodic`

### hydrogen.wang_count · Orbital degeneracy

Summing the dimensions 2ℓ + 1 for ℓ from 0 through n − 1 gives n². Lean proves that these modes span the entire eigenspace for each attractive Coulomb level.

Spatial wave functions without spin in three dimensions. The principal number n is the Lean index plus one. The calculation uses the mode basis independently of the apparent scale error in line 54.

[D. Wang, 13:hydrogen_atom.tex, line 91](https://github.com/DragonWrangler25/8.04-Quantum-Mechanics-Notes/blob/dd46c8262eebaa4760265df7e8a71cacba0466bd/root/13%3Ahydrogen_atom.tex#L91-L91)

`QM.Coulomb.eigenspace_eq_modes`, `QM.Coulomb.multiplicity`, `QM.Coulomb.ground_simple`

## Symmetry

### symmetry.time_reversal · consequence

Conjugating inner products preserves squared transition amplitudes. An antiunitary intertwiner S of self-adjoint Hamiltonians A and B sends the forward motion of A to the backward motion of B, so S U_A(t) = U_B(−t) S.

The intertwining condition includes the operator domains. Taking A = B gives the Hamiltonian symmetry assumed in the source. The statement concerns Hilbert-space evolution alone, leaving the separate stochastic path model aside.

[Dürr et al., reformatted TeX, 0407116.tex, lines 2930–2934](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/0407116/0407116.tex#L2930-L2934) · [arXiv quant-ph/0407116](https://arxiv.org/abs/quant-ph/0407116)

`QM.Symmetry.Transform.transition_preserved`, `QM.Symmetry.Transform.time_reversal`

## Perturbation

### perturbation.first_order · generalization

Along a continuous eigenvector branch the first derivative of the energy is the expectation of the perturbation V. The first derivative of the component along an eigenvector x at another energy μ is ⟨x,Vψ⟩/(E−μ).

Use a differentiable family of bounded Hamiltonians with derivative V. At the point of evaluation the operator is self-adjoint and the chosen eigenvector is normalized. A nearby continuous branch is assumed to exist.

[QuadriviumPress, ch-10-approximation-methods.md, lines 62–89](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-10-approximation-methods.md#L62-L89)

`QM.Perturbation.firstOrder_energy`, `QM.Perturbation.hellmann_feynman`, `QM.Perturbation.mixing_coefficient`

### perturbation.degeneracy · necessary condition

At degeneracy a limiting eigenvector ψ must satisfy ⟨x,Vψ⟩ = E′⟨x,ψ⟩ for every vector x in the same unperturbed eigenspace. This is the first-order eigenvalue equation restricted to that eigenspace.

Use a differentiable bounded Hamiltonian family and a continuous eigenvector branch normalized at the point in question. The projected equation is necessary even when the eigenspace has dimension greater than one.

[QuadriviumPress, ch-10-approximation-methods.md, lines 205–214](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-10-approximation-methods.md#L205-L214)

`QM.Perturbation.degenerate_condition`

### perturbation.switch_on · error bound

For a constant perturbation rV switched on at time zero, the leading transition probability is r² |⟨f,Vi⟩|² (t/ℏ)² sinc²(ΔEt/(2ℏ)). At resonance the sinc factor equals one. The absolute error is at most (|r| ‖V‖ |t|/ℏ)³.

Take bounded self-adjoint unperturbed Hamiltonian and perturbation, orthogonal unit eigenvectors i and f, positive ℏ and ΔE = E_f − E_i. The error estimate controls the approximation over its useful short-time regime.

[QuadriviumPress, ch-10-approximation-methods.md, lines 463–500](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-10-approximation-methods.md#L463-L500)

`QM.Perturbation.duhamel`, `QM.Perturbation.linear_response_error`, `QM.Perturbation.switched_amplitude`, `QM.Perturbation.switched_resonant`, `QM.Perturbation.switched_off_resonant`, `QM.Perturbation.switched_probability_error`, `QM.Perturbation.switched_sinc`, `QM.Perturbation.switched_sinc_error`

## Oscillator

### oscillator.coherent · construction

The number-state series defines a unit vector in the annihilation operator’s domain. It is an eigenvector with eigenvalue α. Every normalized eigenvector for that eigenvalue is a phase multiple of this vector.

Use ℓ² over the natural numbers and any complex α. The result concerns the bare oscillator. The proof starts from the series in Eq. (34). It does not require the formal exponential of unbounded ladder operators.

[S. M. Barnett and B. J. Dalton, 2404.11272.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2404.11272.html) · [arXiv 2404.11272v1](https://arxiv.org/abs/2404.11272v1) · [#S5.E34](https://arxiv.org/html/2404.11272v1#S5.E34) · [#S5.E35](https://arxiv.org/html/2404.11272v1#S5.E35)

`QM.Coherent.amplitude`, `QM.Coherent.norm_state`, `QM.Coherent.state_mem_domain`, `QM.Coherent.annihilation_eigenstate`, `QM.Coherent.normalized_eigenstate_iff`

### oscillator.counts · probability law

A number measurement in a coherent state has a Poisson law with mean and variance |α|². This includes the vacuum at α = 0.

The source treats a real displacement. The formalization permits any complex amplitude and proves the moment identities by summing the number probabilities.

[M. Vaitkus, QuantumBezier_arXiv.tex, lines 692–706](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1809.07287/QuantumBezier_arXiv.tex#L692-L706) · [arXiv 1809.07287](https://arxiv.org/abs/1809.07287)

`QM.Coherent.poisson_weight`, `QM.Coherent.poisson_hasSum`, `QM.Coherent.poisson_mean`, `QM.Coherent.poisson_variance`, `QM.Coherent.number_expectation`, `QM.Coherent.number_variance`

### oscillator.motion · dynamics

A coherent state evolves into another coherent state with label α exp(−iωt) and an overall zero-point phase. The means satisfy the classical oscillator equations and the position–momentum uncertainty product remains ℏ/2.

Use the isolated harmonic oscillator with positive mass, frequency and ℏ. The position and momentum assertions use the self-adjoint operators on the real line.

[J. Moran, S. Kechrimparis and H. Kwon, 2409.08032.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2409.08032.html) · [arXiv 2409.08032v2](https://arxiv.org/abs/2409.08032v2) · [#S2.SS2.p1.1](https://arxiv.org/html/2409.08032v2#S2.SS2.p1.1) · [#S2.E4](https://arxiv.org/html/2409.08032v2#S2.E4)

`QM.Coherent.orbit_eq`, `QM.Coherent.ehrenfest`, `QM.Coherent.wave_equation`, `QM.Coherent.wave_unique`, `QM.Coherent.wave_position_moments`, `QM.Coherent.wave_momentum_moments`, `QM.Coherent.wave_uncertainty`

### oscillator.displacement · worked exercise

Displacing the vacuum by the Weyl operator gives the coherent state. The position law has an exactly normalized Gaussian density with a moving center and a fixed standard deviation √(ℏ/(2mω)).

The exercise has zero initial mean momentum. The proof also treats a nonzero momentum displacement. Wavefunction identities in L² are almost everywhere and the probability formula applies to every measurable position event.

[M. J. Madsen and D. E. Krause, part3.tex, lines 3830–3873](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part3.tex#L3830-L3873)

`QM.Coherent.displaced_ground`, `QM.Coherent.displaced_orbit`, `QM.Coherent.wave_density`, `QM.Coherent.position_probability`, `QM.Coherent.density_integral`, `QM.Coherent.real_displacement_density`, `QM.Coherent.position_variance_integral`

### oscillator.revival · parity and Fourier dynamics

For an oscillator of period T = 2π/ω, evolution through T/2 equals −i times parity. A full period gives a sign change and two periods give exact return. At T/4 the wave is e^(−iπ/4) √κ times its Fourier transform evaluated at κx, with κ = mω/(2πℏ).

These consequences of the energy spacing and ground-state phase use the Fourier convention exp(−2πikx). The transform is unitary on L². The pointwise integral representation additionally requires integrability, and both wave identities hold almost everywhere.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 616–634](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L616-L634)

`QM.Wave.Oscillator.half_revival`, `QM.Wave.Oscillator.revival`, `QM.Wave.Oscillator.two_periods`, `QM.Wave.Oscillator.half_revival_position`, `QM.Wave.Oscillator.quarter_position`, `QM.Wave.Oscillator.quarter_momentum`, `QM.Wave.Oscillator.quarter_fourier`, `QM.Wave.Oscillator.quarter_kernel`

### oscillator.form · energy form and operator domain

Finite mean oscillator energy is equivalent to membership in D(X) ∩ D(P). Its value is ‖Pψ‖²/(2m) + mω²‖Xψ‖²/2. The operator domain is D(X²) ∩ D(P²), and there Hψ is the sum of the two quadratic terms applied to ψ.

The cited article records the dimensionless Hamiltonian and ladder operators. The domain statements are separate analytic results for the real-line oscillator with m, ω and ℏ positive. Interpret the mean as an expectation for normalized states.

[Y. Aikawa, T. Morita and K. Yoshimura, hepv5.tex, lines 317–331](https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/2109.08033/src/hepv5.tex#L317-L331) · [arXiv 2109.08033](https://arxiv.org/abs/2109.08033)

`QM.Wave.Oscillator.ladder_domain_iff`, `QM.Wave.Oscillator.energy_form_hasSum`, `QM.Wave.Oscillator.integrable_energy_iff`, `QM.Wave.Oscillator.energy_integral`, `QM.Wave.Oscillator.weak_equation`, `QM.Wave.Oscillator.graph_iff_weak`, `QM.Wave.Oscillator.domain_iff_squares`, `QM.Wave.Oscillator.hamiltonian_eq_squares`, `QM.Wave.Oscillator.second_products`

### oscillator.zero_point · zero-point fluctuations

The oscillator has lower energy bound ℏω/2. In the vacuum the position variance is ℏ/(2mω), the square of the zero-point fluctuation amplitude. The same variance holds for every coherent displacement.

One mechanical mode is identified with the one-dimensional quantum oscillator. Use the effective mass of that mode and angular frequency ω. The coherent-state calculation includes α = 0.

[M. Aspelmeyer, T. J. Kippenberg and F. Marquardt, rmpv100_final.tex, lines 702–726](https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/1303.0733/src/rmpv100_final.tex#L702-L726) · [arXiv 1303.0733](https://arxiv.org/abs/1303.0733)

`QM.Wave.Oscillator.zero_point_bound`, `QM.Wave.Oscillator.position_mode_graph`, `QM.Wave.Oscillator.momentum_mode_graph`, `QM.Coherent.position_variance_integral`

### oscillator.heisenberg · unbounded observables

Harmonic evolution preserves D(X) ∩ D(P). On this domain the Heisenberg position and momentum rotate with frequency ω. Taking expectations gives m d⟨X⟩/dt = ⟨P⟩ and d⟨P⟩/dt = −mω²⟨X⟩.

The evolution law for Weyl operators is valid on all L² states. Differentiating it in the strong topology gives the graph identities. For the measured means take a normalized state with finite second moments of X and P. No Hamiltonian-domain condition is imposed.

[QuadriviumPress, ch-04-time-evolution.md, lines 725–736](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L725-L736)

`QM.Wave.Oscillator.coherent_complete`, `QM.Wave.Oscillator.evolve_displacement`, `QM.Wave.Oscillator.rotated_characteristic`, `QM.Wave.Oscillator.common_domain_iff`, `QM.Wave.Oscillator.position_evolution_graph`, `QM.Wave.Oscillator.momentum_evolution_graph`, `QM.Wave.Oscillator.mean_position_evolution`, `QM.Wave.Oscillator.mean_momentum_evolution`, `QM.Wave.Oscillator.ehrenfest`

### oscillator.energy_tail · finite mean without a strong derivative

A normalized oscillator state with level probabilities proportional to (n+1)⁻³ has finite mean energy, infinite energy variance and an orbit with no norm derivative at any time.

The text gives the oscillator ladder. This constructed superposition belongs to the form domain of the real-line oscillator and lies outside the operator domain. The differential graph is also characterized using Schwartz tests.

[QuadriviumPress, ch-07-one-dimensional-wave-mechanics.md, lines 562–634](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L562-L634)

`QM.Wave.Oscillator.tail_probability`, `QM.Wave.Oscillator.tail_mem_common`, `QM.Wave.Oscillator.tail_not_mem`, `QM.Wave.Oscillator.tail_mean_finite`, `QM.Wave.Oscillator.tail_variance_infinite`, `QM.Wave.Oscillator.tail_nowhere_differentiable`, `QM.Wave.Oscillator.graph_iff_distributional`, `QM.Wave.Oscillator.distributional_iff_squares`

## Free

### free.energy_law · energy measurement

The measured free energy has the pushforward of the momentum law by p ↦ p²/(2m). Its mean is finite precisely on the momentum domain. Membership in the Hamiltonian domain requires the fourth momentum moment to be finite.

The text supplies the free dispersion and phase. The domain equivalences follow from the self-adjoint spectral representation on the real line.

[QuadriviumPress, ch-06-position-momentum.md, lines 701–711](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L701-L711)

`QM.Wave.FreeParticle.energy_measure_of_momentum`, `QM.Wave.FreeParticle.measureEnergy_propagator`, `QM.Wave.FreeParticle.integrable_energy_iff`, `QM.Wave.FreeParticle.mem_hamiltonian_iff_momentum_fourth`, `QM.Wave.FreeParticle.energy_integral`

### free.gaussian_motion · moving Gaussian

For initial width σ, mean position a and mean momentum p, the measured position stays Gaussian with mean a + tp/m and variance σ² + (tℏ/(2mσ))². The Gaussian momentum law is time independent.

Use a minimum-uncertainty Gaussian of width σ > 0 on the whole line. The proof also computes the law and mean of the kinetic energy and checks the strong Schrödinger equation.

[QuadriviumPress, ch-06-position-momentum.md, lines 708–728](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-06-position-momentum.md#L708-L728)

`QM.Wave.FreeParticle.movingGaussian_position_law`, `QM.Wave.FreeParticle.movingGaussian_momentum_law`, `QM.Wave.FreeParticle.movingGaussian_position_mean`, `QM.Wave.FreeParticle.movingGaussian_momentum_mean`, `QM.Wave.FreeParticle.movingGaussian_position_variance`, `QM.Wave.FreeParticle.movingGaussian_momentum_variance`, `QM.Wave.FreeParticle.movingGaussian_energy_law`, `QM.Wave.FreeParticle.movingGaussian_energy_mean`, `QM.Wave.FreeParticle.movingGaussian_solution`

### free.two_times · position at two times

For free motion the position variances at s and t obey Var(Xₛ) Var(Xₜ) ≥ [ℏ(t−s)/(2m)]². The bound is attained. Finiteness at two distinct times characterizes the common domain of X and P after transport.

The reference gives free evolution in Fourier space. The inequality is a consequence for any normalized initial wavefunction, using extended variances. Each variance refers to a separate preparation.

[M. J. Madsen and D. E. Krause, part2.tex, lines 2409–2446](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part2.tex#L2409-L2446)

`QM.Wave.FreeParticle.position_propagator_graph`, `QM.Wave.FreeParticle.common_domain_iff`, `QM.Wave.FreeParticle.ehrenfest`, `QM.Wave.FreeParticle.variance_propagator`, `QM.Wave.FreeParticle.two_position_variances_iff`, `QM.Wave.FreeParticle.two_time_uncertainty`, `QM.Wave.FreeParticle.focusingPacket_saturates`, `QM.Wave.FreeParticle.two_time_uncertainty_sharp`

## Thermal

### thermal.gibbs · canonical ensemble

The Gibbs state is exp(−βH)/Z. Its logarithm is −βH − log(Z)I. The state is strictly positive. The derivative of the mean energy with respect to β is minus the energy variance.

The passage supplies the finite density matrix and logarithm. The response identity is proved for finite Hermitian H by differentiating its eigenvalue sums. For positive k and T the heat capacity is the variance divided by kT².

[A. C. Wall, rindler5.tex, lines 168–176](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1007.1493v2/rindler5.tex#L168-L176) · [arXiv 1007.1493](https://arxiv.org/abs/1007.1493)

`QM.Thermal.partition_sum`, `QM.Thermal.gibbs_matrix`, `QM.Thermal.gibbs_expansion`, `QM.Thermal.gibbs_posDef`, `QM.Thermal.log_gibbs`, `QM.Thermal.log_partition_deriv`, `QM.Thermal.internalEnergy_deriv`, `QM.Thermal.heatCapacity_fluctuation`, `QM.Thermal.heatCapacity_nonneg`

### thermal.klein · relative entropy

The quantum relative entropy is bounded below by half the squared Hilbert–Schmidt distance. Equality to zero characterizes identical states.

Use natural logarithms and finite density matrices. The passage gives trace convexity and positivity. The quadratic remainder follows from a separate eigenvalue argument, including the case of infinite relative entropy.

[M. Rangamani and T. Takayanagi, hee-arxiv-v2.tex, lines 735–758](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1609.01287/hee-arxiv-v2.tex#L735-L758) · [arXiv 1609.01287](https://arxiv.org/abs/1609.01287)

`QM.Thermal.klein_on_support`, `QM.Thermal.klein`, `QM.Thermal.relative_zero_iff`

### thermal.variational · equilibrium and stability

At positive inverse temperature the Gibbs density matrix uniquely minimizes the free energy. The excess free energy multiplied by β is exactly the relative entropy from the thermal state.

H is a Hermitian matrix on a nonempty finite basis. The trial state may have a kernel. The bound extends to a quantitative Hilbert–Schmidt distance estimate.

[H. Casini and M. Huerta, lectures1.tex, lines 369–388](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/2201.13310/lectures1.tex#L369-L388) · [arXiv 2201.13310](https://arxiv.org/abs/2201.13310)

`QM.Thermal.relative_freeEnergy`, `QM.Thermal.freeEnergy_stability`, `QM.Thermal.freeEnergy_minimum`, `QM.Thermal.unique_minimizer`, `QM.Thermal.entropy_maximum`

### thermal.limits · temperature limits

As T decreases to zero, the canonical matrix tends to the ground projection divided by its degeneracy g, and the entropy tends to k log g. As T tends to infinity, the state tends to I/d and the entropy to k log d.

The source gives the equilibrium convention. These limits are derived for fixed finite dimension d, positive k and a time-independent Hamiltonian. Degeneracy is counted with multiplicity.

[A. C. Wall, rindler5.tex, lines 159–176](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1007.1493v2/rindler5.tex#L159-L176) · [arXiv 1007.1493](https://arxiv.org/abs/1007.1493)

`QM.Thermal.zero_temperature`, `QM.Thermal.infinite_temperature`, `QM.Thermal.entropy_zero_temperature`, `QM.Thermal.entropy_infinite_temperature`, `QM.Thermal.energy_cold`, `QM.Thermal.freeEnergy_cold`

### thermal.passivity · passivity

No cyclic unitary drive extracts positive mean work from a positive-temperature Gibbs state. For two Hamiltonians, mean work done on the isolated system is at least the equilibrium free-energy change.

The passage defines passivity. The inequality compares two nonempty finite spectra at the same positive inverse temperature. Equality requires the actual final state to equal the final Gibbs state.

[O. A. D. Molitor and Ł. Rudnicki, 2402.10730.pdf](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2402.10730.pdf) · [arXiv 2402.10730v1](https://arxiv.org/abs/2402.10730v1) · [PDF page 2](https://arxiv.org/pdf/2402.10730v1#page=2)

`QM.Thermal.work_bound`, `QM.Thermal.work_saturates_iff`, `QM.Thermal.passive`, `QM.Thermal.passive_eq_iff`, `QM.Thermal.dissipated_work`

### thermal.measurements · work protocol

Two energy measurements with a unitary drive between them give normalized path probabilities. The average of the final minus initial energy is the change in mean system energy for the initial thermal state.

The formalization uses the finite-system protocol in the introductory passage. It resolves eigenbasis indices, including degeneracies, and starts with a Gibbs state. No field-theory assertion is used.

[R. L. S. Costa, M. L. W. Basso, J. Maziero and L. C. Céleri, 2510.08265.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2510.08265.html) · [arXiv 2510.08265v1](https://arxiv.org/abs/2510.08265v1) · [#S2.SS3.p1](https://arxiv.org/html/2510.08265v1#S2.SS3.p1)

`QM.Thermal.gibbs_measure`, `QM.Thermal.joint_measure`, `QM.Thermal.joint_first`, `QM.Thermal.joint_second`, `QM.Thermal.joint_normalized`, `QM.Thermal.meanWork_measure`

### thermal.fluctuations · fluctuation relations

The forward and reverse work distributions satisfy the multiplicative Crooks relation. The average of exp(−βW) is the partition function ratio and equals one for a cycle.

W is work done on a finite isolated system with a unitary drive. Reverse evolution uses the adjoint drive and the final Gibbs state. The cited example is cyclic. The proof also treats unequal endpoint Hamiltonians.

[R. L. S. Costa, M. L. W. Basso, J. Maziero and L. C. Céleri, 2510.08265.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2510.08265.html) · [arXiv 2510.08265v1](https://arxiv.org/abs/2510.08265v1) · [#S3.SS1.p6](https://arxiv.org/html/2510.08265v1#S3.SS1.p6)

`QM.Thermal.crooks_path`, `QM.Thermal.crooks`, `QM.Thermal.jarzynski_ratio`, `QM.Thermal.jarzynski`, `QM.Thermal.jarzynski_cycle`, `QM.Thermal.work_lower_tail`

### thermal.free_fermions · fermionic equilibrium

For a finite free Fermi gas the one-body correlation operator is (I + exp(β(h−μI)))⁻¹. The grand partition function factors into one term per orbital.

Use a Hermitian one-particle matrix, including non-diagonal hopping. The chemical potential shifts the one-body matrix. The trace on occupation space covers all particle numbers.

[M. Stroeks, D. Lenterman, B. Terhal and Y. Herasymenko, 2409.04550.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2409.04550.html) · [arXiv 2409.04550v4](https://arxiv.org/abs/2409.04550v4) · [#S4.E3](https://arxiv.org/html/2409.04550v4#S4.E3)

`QM.Thermal.Fermi.grand_occupation`, `QM.Thermal.Fermi.correlation_kernel`, `QM.Thermal.Fermi.grand_mean_number`, `QM.Thermal.Fermi.grand_partition_product`, `QM.Thermal.Fermi.grand_log_deriv_mu`, `QM.Thermal.Fermi.number_deriv_mu`

### thermal.wick · Wick determinant

A normal-ordered equilibrium correlation with n creations followed by n annihilations in reverse order is the determinant of the matrix of two-point contractions.

Use a finite free Fermi system and a number-preserving quadratic Hamiltonian. The proof treats arbitrary one-body orbitals and all n, including zero.

[M. Stroeks, D. Lenterman, B. Terhal and Y. Herasymenko, 2409.04550.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2409.04550.html) · [arXiv 2409.04550v4](https://arxiv.org/abs/2409.04550v4) · [#S2.p2, passage 2](https://arxiv.org/html/2409.04550v4#S2.p2)

`QM.Thermal.Fermi.thermal_contraction`, `QM.Thermal.Fermi.wick`, `QM.Thermal.Fermi.wick_positive`

### thermal.heat_capacity · energy fluctuations and heat capacity

The canonical heat capacity equals the variance of the energy divided by k times the square of temperature. It is nonnegative.

Use the final expression in the student notes. The intermediate line at 1024 has the opposite sign. Lean assumes a finite nonempty system, k > 0 and T > 0.

[W. Seago, statphys.tex, lines 1034–1040](https://github.com/WilloughbySeago/Uni-Notes/blob/2a602a3dc10425d17e2ef14259a38d3c03e3c601/year-4/Statistical-Physics/statphys.tex#L1034-L1040)

`QM.Thermal.heatCapacity_fluctuation`, `QM.Thermal.heatCapacity_nonneg`, `QM.Thermal.energyAt_monotone`

### thermal.spectral_gibbs · Canonical state in an energy eigenbasis

The trace of the heat operator is the partition function Z. The normalized state commutes with time evolution, its purity is Z(2β)/Z(β)² and its energy law is a sum of point masses with Boltzmann weights.

Nonempty complete energy eigenbasis and a finite sum of the positive Boltzmann weights, allowing infinitely many levels. The source gives the canonical prescription. Lean proves convergence in trace norm and an integrability criterion for unbounded energy readouts. Modes are counted with multiplicity.

[Tobias J. Osborne, lec22.tex, lines 45–55](https://github.com/tobiasosborne/theoretical-physics-C/blob/267293f35d261c74d6d354db311a89fa3b15f47f/latex/lectures/en/lec22.tex#L45-L55)

`QM.Ensemble.boltzmann_pos`, `QM.Ensemble.boltzmann_add`, `QM.Ensemble.boltzmann_le`, `QM.Ensemble.partition_pos`, `QM.Ensemble.heat_trace`, `QM.Ensemble.heat_norm`, `QM.Ensemble.heat_mode`, `QM.Ensemble.heat_nonneg`, `QM.Ensemble.summable_add`, `QM.Ensemble.heat_mul`, `QM.Ensemble.weight_pos`, `QM.Ensemble.weight_hasSum`, `QM.Ensemble.gibbs_mode`, `QM.Ensemble.gibbs_rescale`, `QM.Ensemble.gibbs_stationary`, `QM.Ensemble.gibbs_readout`, `QM.Ensemble.gibbs_purity`, `QM.Ensemble.countable_modes`, `QM.Ensemble.gibbs_law`, `QM.Ensemble.gibbs_integrable`, `QM.Ensemble.gibbs_integral`, `QM.Ensemble.gibbs_atom`, `QM.Ensemble.symbol_measurable`, `QM.Ensemble.symbol_bounded`, `QM.Ensemble.heat_function`, `QM.Ensemble.push_fixed`, `QM.Ensemble.fixed`

## Product

### product.trotter_constant · first-order splitting

For n equal time steps the error is bounded by ‖[A,B]‖ t²/(2ℏ²n).

Use two bounded self-adjoint terms on any complex Hilbert space, n positive and arbitrary real time. The paper writes the generators as skew-adjoint operators. Repetition uses contraction of every factor.

[F. Casas and A. Murua, source0.tex, lines 1184–1188](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/197630/source0.tex#L1184-L1188) · [arXiv 2604.01026v1](https://arxiv.org/abs/2604.01026v1)

`QM.ProductFormula.split_error`, `QM.ProductFormula.trotter_error`, `QM.ProductFormula.trotter`

### product.strang_constant · symmetric splitting

The n-step A/2, B, A/2 product incurs error at most (‖[A,[A,B]]‖ + 2‖[B,[B,A]]‖)|t|³/(24ℏ³n²).

The source gives the local estimate for two generators. Here A and B are bounded self-adjoint operators, the generators are −iA/ℏ and −iB/ℏ, and n is a positive integer.

[F. Casas and A. Murua, source0.tex, lines 1190–1215](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/197630/source0.tex#L1190-L1215) · [arXiv 2604.01026v1](https://arxiv.org/abs/2604.01026v1)

`QM.ProductFormula.strang_step_error`, `QM.ProductFormula.strang_error`, `QM.ProductFormula.strang`

## Boson

### boson.ladders · bosonic Fock representation

In mode i the squared norms of annihilation and creation on an occupation ket are nᵢ and nᵢ + 1. Annihilation kills the vacuum. The closed operators are adjoints of one another and have the same domain.

Take finitely many modes and unrestricted nonnegative integer occupations. The reference specifies the occupation basis and ladder amplitudes. The graph closures and adjoint statements use finite-particle truncations and the square-summability test.

[P. Costa Rico, P. Gondolf and T. Möbus, source0.tex, lines 180–186](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/190307/source0.tex#L180-L186) · [arXiv 2512.04066v2](https://arxiv.org/abs/2512.04066v2)

`QM.Boson.core_dense`, `QM.Boson.ket_orthonormal`, `QM.Boson.ann_vacuum`, `QM.Boson.cre_vacuum`, `QM.Boson.ann_e_norm_sq`, `QM.Boson.cre_e_norm_sq`, `QM.Boson.annihilation_adjoint`, `QM.Boson.creation_adjoint`, `QM.Boson.annihilation_domain_iff`, `QM.Boson.creation_domain_iff`, `QM.Boson.same_domain`, `QM.Boson.creation_norm_sq`

### boson.ccr · canonical commutators

The mixed commutator [aᵢ,aⱼ†] is δᵢⱼ times the identity. Annihilators commute with one another and creators commute with one another.

The unbounded equalities hold on the intersection of the two product domains. The proof first establishes the algebra on a dense invariant core. There is no finite occupation cutoff.

[P. Costa Rico, P. Gondolf and T. Möbus, source0.tex, lines 180–186](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/190307/source0.tex#L180-L186) · [arXiv 2512.04066v2](https://arxiv.org/abs/2512.04066v2)

`QM.Boson.ccr`, `QM.Boson.ccr_closed`, `QM.Boson.annihilation_commutator`, `QM.Boson.creation_commutator`, `QM.Boson.ladders_unbounded`

### boson.second_quantization · one-particle observables on Fock space

The closed lift of a Hermitian matrix is self-adjoint on bosonic Fock space. Its vacuum value is zero, it acts by the original matrix on one particle, and lifting the identity gives the full number operator. Its evolution preserves the number distribution.

The text defines the direct sum over particle sectors. The formal model uses occupation amplitudes for finitely many modes and unbounded particle number. The estimates involving N apply on D(N). The adjoint theorem also treats matrices without a symmetry assumption.

[Y. Matsuzawa, I. Sasaki and K. Usami, bogo.tex, lines 401–413](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1910.13487/bogo.tex#L401-L413) · [arXiv 1910.13487](https://arxiv.org/abs/1910.13487)

`QM.Boson.dGamma_closure`, `QM.Boson.dGamma_adjoint`, `QM.Boson.dGamma_selfAdjoint`, `QM.Boson.dGamma_vacuum`, `QM.Boson.dGamma_oneParticle`, `QM.Boson.dGamma_identity`, `QM.Boson.dGamma_diagonal`, `QM.Boson.dGamma_action`, `QM.Boson.dGamma_norm_le`, `QM.Boson.number_eigenvalue_iff`, `QM.Boson.dGammaCore_commutator`, `QM.Boson.dGamma_commutator_le`, `QM.Boson.number_law_conserved`

### boson.hong_ou_mandel · two-boson interference

For one identical boson in each input of a balanced lossless beam splitter the coincidence amplitude vanishes. Each of the two bunched outcomes has probability one half.

The source describes destructive interference of the two coincidence amplitudes. The model has two modes with no distinguishability register or loss. The rotation is derived from the Hermitian one-particle generator and its Fock lift at coupling times duration π/4.

[M. Mohageg et al., 2111.15591.pdf](https://github.com/KwiatLab/group-website-jekyll/blob/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/The%20deep%20space%20quantum%20link%20prospective%20fundamental%20physics%20experiments%20using%20long%20baseline%20quantum%20optics.pdf) · [arXiv 2111.15591](https://arxiv.org/abs/2111.15591) · [DOI 10.1140/epjqt/s40507-022-00143-0](https://doi.org/10.1140/epjqt/s40507-022-00143-0) · [PDF page 15](https://raw.githubusercontent.com/KwiatLab/group-website-jekyll/c3c9687724cc9dc50dbb34fed2d8d1f4a9de9ec2/papers/My%20Collection.Data/PDF/The%20deep%20space%20quantum%20link%20prospective%20fundamental%20physics%20experiments%20using%20long%20baseline%20quantum%20optics.pdf#page=15)

`QM.Boson.evolve_prepare`, `QM.Boson.BeamSplitter.orbital`, `QM.Boson.BeamSplitter.pair_output`, `QM.Boson.BeamSplitter.coincidence_probability`, `QM.Boson.BeamSplitter.bunching_left`, `QM.Boson.BeamSplitter.bunching_right`, `QM.Boson.BeamSplitter.hong_ou_mandel`

### boson.coherent_ports · bright and dark outputs

At a balanced splitter two identical coherent amplitudes yield one output of twice the input intensity and one vacuum. Reversing the relative phase exchanges the dark and bright ports. For one quantum in each input the coincidence amplitude is zero.

The beam splitter uses the real rotation convention in the cited 50/50 transformation. Port counting probabilities come from spectral projections. Light is modeled with two ideal bosonic modes and no losses.

[U. Leonhardt, text.tex, lines 1964–1993](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0305007/text.tex#L1964-L1993) · [arXiv quant-ph/0305007](https://arxiv.org/abs/quant-ph/0305007)

`QM.Boson.joint_eigenstate_iff`, `QM.Boson.coherent_sector`, `QM.Boson.norm_power_sq`, `QM.Boson.evolve_coherent`, `QM.Boson.coherent_total_poisson`, `QM.Boson.coherent_mode_poisson`, `QM.Boson.BeamSplitter.equal_inputs`, `QM.Boson.BeamSplitter.opposite_inputs`, `QM.Boson.BeamSplitter.bright_dark`, `QM.Boson.BeamSplitter.hong_ou_mandel`

### boson.permanent · bosonic transition amplitudes

For equally populated input and output sectors the amplitude is the permanent of the repeated-mode matrix divided by the product of the square roots of all input and output occupation factorials. Probabilities sum to one and vanish between different number sectors.

Equation 18 uses an input-first convention. In Lean matrix rows label outputs and columns label inputs. A finite one-particle isometry suffices, allowing additional output modes. The dynamical result uses a Hermitian generator.

[S. Chin and J. Huh, s41598-018-24302-5.pdf](https://github.com/manjunath5496/999-Quantum-Physics-Articles/blob/6be8c6edf58c397d8c643710796bf0df2394f1f7/s41598-018-24302-5.pdf) · [arXiv 1605.08506](https://arxiv.org/abs/1605.08506) · [DOI 10.1038/s41598-018-24302-5](https://doi.org/10.1038/s41598-018-24302-5) · [PDF page 5](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/s41598-018-24302-5.pdf#page=5)

`QM.Boson.prepare_ports_norm_sq`, `QM.Boson.packet_inner`, `QM.Boson.gamma_prepare`, `QM.Boson.gamma_mul`, `QM.Boson.packet_transition`, `QM.Boson.permanent_amplitude`, `QM.Boson.permanent_probability`, `QM.Boson.gamma_selection`, `QM.Boson.permanent_normalized`, `QM.Boson.evolve_eq_gamma`, `QM.Boson.evolve_permanent_probability`, `QM.Boson.packet_first_quantized`, `QM.Boson.coordinates_gamma`, `QM.Boson.firstQuantization_gamma`, `QM.Boson.ordered_grouped`, `QM.Boson.ordered_port`, `QM.Boson.tensorPower_grouped`

### boson.spatial_modes · symmetric wavefunctions and particle counts

Fixed-number Fock states are unitarily equivalent to symmetric ordered wavefunctions. The interferometer acts by the tensor power on a sector. Grouping output words by occupation gives the permanent probability.

The article considers a finite, ideal unitary interferometer. The Lean map also allows isometries into more modes. Its Hilbert direct sum over all particle numbers is an extension of the fixed-number construction.

[S. Novák and R. García-Patrón, 2412.18664.html](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2412.18664.html) · [arXiv 2412.18664v2](https://arxiv.org/abs/2412.18664v2) · [#S2.SS1.p1.9](https://arxiv.org/html/2412.18664v2#S2.SS1.p1.9) · [#S2.SS1.p1.15](https://arxiv.org/html/2412.18664v2#S2.SS1.p1.15) · [#S2.SS1.p2.2](https://arxiv.org/html/2412.18664v2#S2.SS1.p2.2) · [#S2.SS1.p2.7](https://arxiv.org/html/2412.18664v2#S2.SS1.p2.7) · [#S2.SS1.SSS1.p1.2](https://arxiv.org/html/2412.18664v2#S2.SS1.SSS1.p1.2) · [#S2.SS1.SSS1.p1.8](https://arxiv.org/html/2412.18664v2#S2.SS1.SSS1.p1.8)

`QM.Boson.wave_bosonic`, `QM.Boson.packet_first_quantized`, `QM.Boson.coordinates_inner`, `QM.Boson.firstQuantization_apply`, `QM.Boson.firstQuantization_inverse`, `QM.Boson.firstQuantization_gamma`, `QM.Boson.ordered_grouped`, `QM.Boson.ordered_port`, `QM.Boson.tensorPower_grouped`, `QM.Boson.fockEquivalence_apply`, `QM.Boson.fockEquivalence_inverse`, `QM.Boson.fock_gamma`

### boson.hubbard · Bose–Hubbard kinetic and pair interaction terms

Each on-site pair contributes one copy of the interaction coefficient. The closed Hamiltonian is self-adjoint for Hermitian hopping. In each number sector the evolution is the finite matrix exponential. For a nonzero uniform interaction the full operator domain is the domain of the square of the number operator. The two-site specialization has coherent pair transfer at J = √3 ε and U = 4 ε, ε > 0.

Equation 1 uses nearest-neighbor hopping in two dimensions with amplitude −J. Lean permits any finite set of sites and does not impose a particle cutoff. The domain and evolution claims are deductions. No thermodynamic limit or critical point is asserted.

[M. Łącki, B. Damski and J. Zakrzewski, srep38340.pdf](https://github.com/manjunath5496/999-Quantum-Physics-Articles/blob/6be8c6edf58c397d8c643710796bf0df2394f1f7/srep38340.pdf) · [arXiv 1605.04316](https://arxiv.org/abs/1605.04316) · [DOI 10.1038/srep38340](https://doi.org/10.1038/srep38340) · [PDF page 1](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/srep38340.pdf#page=1)

`QM.BoseHubbard.interaction_simple`, `QM.BoseHubbard.quartic_e`, `QM.BoseHubbard.interaction_quartic`, `QM.BoseHubbard.closure_matrix`, `QM.BoseHubbard.selfAdjoint`, `QM.BoseHubbard.domain_blocks`, `QM.BoseHubbard.coordinates_action`, `QM.BoseHubbard.sector_invariant`, `QM.BoseHubbard.component_evolution`, `QM.BoseHubbard.sector_probability`, `QM.BoseHubbard.numberSquared_domain`, `QM.BoseHubbard.numberSquared_eq`, `QM.BoseHubbard.repulsive_domain`, `QM.BoseHubbard.attractive_domain`, `QM.BoseHubbard.uniform_domain`, `QM.BoseHubbard.uniform_sum`, `QM.BoseHubbard.Dimer.energy_state`, `QM.BoseHubbard.Dimer.two_energy_iff`, `QM.BoseHubbard.Dimer.flow_state`, `QM.BoseHubbard.Dimer.separated_statistics`, `QM.BoseHubbard.Dimer.pair_superposition_statistics`, `QM.BoseHubbard.Dimer.pair_transfer`, `QM.BoseHubbard.Dimer.revival`

### boson.atomic · atomic limit of the Bose–Hubbard model

At zero hopping and positive on-site repulsion U, a uniform occupancy n minimizes the energy at U(n−1) ≤ μ ≤ Un for n ≥ 1. The vacuum minimizes for μ ≤ 0. At μ = Un the ground-space dimension is 2 raised to the number of sites.

Equation (5) fixes the coupling and chemical-potential convention. The proof specializes to zero hopping on a finite site set, with unrestricted occupations. The degeneracy and excitation gap are derived in Lean independently of the numerical truncations of the paper.

[S. S. Jahromi and R. Orús, s41598-020-75548-x.pdf](https://github.com/manjunath5496/999-Quantum-Physics-Articles/blob/6be8c6edf58c397d8c643710796bf0df2394f1f7/s41598-020-75548-x.pdf) · [arXiv 2005.00314](https://arxiv.org/abs/2005.00314) · [DOI 10.1038/s41598-020-75548-x](https://doi.org/10.1038/s41598-020-75548-x) · [PDF page 3](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/s41598-020-75548-x.pdf#page=3)

`QM.BoseHubbard.Atomic.successor_cell`, `QM.BoseHubbard.Atomic.cell_exists`, `QM.BoseHubbard.Atomic.particle_cost`, `QM.BoseHubbard.Atomic.hole_cost`, `QM.BoseHubbard.Atomic.site_le`, `QM.BoseHubbard.Atomic.site_min_iff`, `QM.BoseHubbard.Atomic.excitation_pos`, `QM.BoseHubbard.Atomic.site_gap`, `QM.BoseHubbard.Atomic.excitation_attained`, `QM.BoseHubbard.Atomic.boundary_cell`, `QM.BoseHubbard.Atomic.grand_selfAdjoint`, `QM.BoseHubbard.Atomic.level_lower`, `QM.BoseHubbard.Atomic.level_gap`, `QM.BoseHubbard.Atomic.gap_attained`, `QM.BoseHubbard.Atomic.hamiltonian_eq`, `QM.BoseHubbard.Atomic.plateau_iff`, `QM.BoseHubbard.Atomic.minimum_iff`, `QM.BoseHubbard.Atomic.gap_bound`, `QM.BoseHubbard.Atomic.simple_iff`, `QM.BoseHubbard.Atomic.unique_ground`, `QM.BoseHubbard.Atomic.interior_rank`, `QM.BoseHubbard.Atomic.boundary_eigenspace`, `QM.BoseHubbard.Atomic.boundary_finite`, `QM.BoseHubbard.Atomic.boundary_rank`, `QM.BoseHubbard.Atomic.ground`, `QM.BoseHubbard.Atomic.first_excitation`

## Fermion

### fermion.occupation_equivalence · antisymmetry and mode operators

Ordered creation operators implement normalized antisymmetrization in overlaps and occupation amplitudes. Two creators or two annihilators anticommute. A mixed pair has anticommutator δᵢⱼ.

An ordered finite mode set fixes the sign convention. The input orbital list need not be orthonormal. Repeated modes vanish by antisymmetry.

[M. Medvidović and J. Robledo Moreno, 2402.11014.html](https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/2402.11014.html) · [arXiv 2402.11014v2](https://arxiv.org/abs/2402.11014v2) · [#S3.E41](https://arxiv.org/html/2402.11014v2#S3.E41) · [#S3.E44](https://arxiv.org/html/2402.11014v2#S3.E44)

`QM.Fermion.slater_first_quantized`, `QM.Fermion.slater_first_quantized_amplitude`, `QM.Fermion.car_create`, `QM.Fermion.car_annihilate`, `QM.Fermion.car_mixed`

### fermion.one_body_terms · number-preserving hopping and one-body energies

The lift of a Hermitian one-particle matrix is self-adjoint and commutes with total number. Each symmetric hopping term is self-adjoint and also commutes with number.

These theorems apply to the one-body part of equation 42 and the hopping terms of equation 43. They allow spin to be part of a mode label. This entry makes no claim about a general two-body coefficient tensor.

[M. Medvidović and J. Robledo Moreno, 2402.11014.html](https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/2402.11014.html) · [arXiv 2402.11014v2](https://arxiv.org/abs/2402.11014v2) · [#S3.E42](https://arxiv.org/html/2402.11014v2#S3.E42) · [#S3.E43](https://arxiv.org/html/2402.11014v2#S3.E43)

`QM.Fermion.dGamma_selfAdjoint`, `QM.Fermion.number_dGamma`, `QM.Fermion.hopping_selfAdjoint`, `QM.Fermion.number_hopping`

### fermion.one_particle_action · one-electron action of a fermion bilinear

On a one-electron state the second-quantized operator acts by its original one-body matrix. The mixed anticommutator reduces to the identity for the same mode and vanishes between different modes.

A finite ordered set of orthonormal modes and complex amplitudes is used here. The one-particle action holds without a Hermiticity assumption.

[F. A. Evangelista, second-quantization.tex, lines 135–168](https://github.com/fevangelista/CHEM532-ElectronicStructure-Notes/blob/635c9df4951c89b6beb85dfaf546ffa9ad615df0/second-quantization/second-quantization.tex#L135-L168)

`QM.Fermion.car_annihilate`, `QM.Fermion.car_mixed`, `QM.Fermion.dGamma_apply`, `QM.Fermion.dGamma_creator`, `QM.Fermion.dGamma_oneParticle`, `QM.Fermion.dGamma_singleton`

### fermion.two_body · electronic and spinful Hubbard Hamiltonians

Adding the normally ordered two-body term preserves particle number. Hermitian coefficients give self-adjoint evolution. Selecting hopping and on-site coefficients yields the spinful Hubbard Hamiltonian with interaction U times the number of doubly occupied sites.

Finite ordered sites with two spin modes per site. The integral matrix is indexed by ordered pairs. The factor 1/2 removes the two orders of opposite spins in the on-site specialization. Each undirected bond is supplied once, with a real hopping amplitude.

[M. Medvidović and J. Robledo Moreno, 2402.11014.html](https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/2402.11014.html) · [arXiv 2402.11014v2](https://arxiv.org/abs/2402.11014v2) · [#S3.E42](https://arxiv.org/html/2402.11014v2#S3.E42) · [#S3.E43](https://arxiv.org/html/2402.11014v2#S3.E43)

`QM.Hubbard.quartic_adjoint`, `QM.Hubbard.quartic_exchange_left`, `QM.Hubbard.quartic_exchange_right`, `QM.Hubbard.quartic_repeat_left`, `QM.Hubbard.quartic_repeat_right`, `QM.Hubbard.transfer_product`, `QM.Hubbard.transfer_commutator`, `QM.Hubbard.quartic_ordered`, `QM.Hubbard.quartic_density`, `QM.Hubbard.number_quartic`, `QM.Hubbard.quartic_vacuum`, `QM.Hubbard.dimension`, `QM.Hubbard.doublon_projection`, `QM.Hubbard.doublon_quartic`, `QM.Hubbard.doublon_ket`, `QM.Hubbard.doublon_weight`, `QM.Hubbard.interaction_diagonal`, `QM.Hubbard.interaction_mean`, `QM.Hubbard.interaction_vacuum`, `QM.Hubbard.interaction_singleton`, `QM.Hubbard.uniform`, `QM.Hubbard.selfAdjoint`, `QM.Hubbard.grand_selfAdjoint`, `QM.Hubbard.number_conserved`, `QM.Hubbard.number_grand`, `QM.Hubbard.sector_invariant`, `QM.Hubbard.sector_probability`, `QM.Hubbard.grand_sector_probability`, `QM.Hubbard.onsite_mean`, `QM.Hubbard.grand_vacuum`, `QM.Hubbard.no_double_occupation`, `QM.Hubbard.one_particle`, `QM.Hubbard.lift_adjoint`, `QM.Hubbard.number_pairLine`, `QM.Hubbard.bond_eq`, `QM.Hubbard.local_pairLine`, `QM.Hubbard.electronic_formula`, `QM.Hubbard.electronic_adjoint`, `QM.Hubbard.electronic_selfAdjoint`, `QM.Hubbard.number_electronic`, `QM.Hubbard.electronic_sector_probability`, `QM.Hubbard.dGamma_spinMatrix`, `QM.Hubbard.spinMatrix_hermitian`, `QM.Hubbard.hoppingMatrix_hermitian`, `QM.Hubbard.onsiteMatrix_hermitian`, `QM.Hubbard.lift_hopping`, `QM.Hubbard.lift_onsite`, `QM.Hubbard.electronic_eq`, `QM.Hubbard.kinetic_dGamma`, `QM.Hubbard.free_slater`, `QM.Hubbard.free_transition`

### fermion.eta_pairs · staggered pairs and exact interacting eigenstates

A staggered pair creator raises the grand energy by U − 2μ and increases particle number by two. Its nth power on the vacuum has squared norm n! L!/(L−n)! up to n = L on L sites. The normalized nonzero states form an orthonormal family with exact time evolution. The states are spin singlets with maximal pseudospin. The exact off-site pair correlation has modulus n(L−n)/(L(L−1)) for distinct sites. The correlation formula is an additional derivation from the fermion algebra.

Finite sites with a real hopping on each bond. The site weights are opposite across each bond and have unit modulus for normalization. The displayed endpoint ket in the transcription represents a ray. Literal ladder powers require the stated normalization.

[S. Moudgalya, B. A. Bernevig and N. Regnault, main.typ, lines 683–791](https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/2109.00548/main.typ#L683-L791) · [arXiv 2109.00548](https://arxiv.org/abs/2109.00548)

`QM.Hubbard.transfer_create`, `QM.Hubbard.transfer_annihilate`, `QM.Hubbard.pair_projector`, `QM.Hubbard.pair_norm`, `QM.Hubbard.pairs_commute`, `QM.Hubbard.pair_square`, `QM.Hubbard.number_pair`, `QM.Hubbard.interaction_pair`, `QM.Hubbard.remove_create`, `QM.Hubbard.signs_unit`, `QM.Hubbard.signs_staggered`, `QM.Hubbard.bond_eta`, `QM.Hubbard.kinetic_eta`, `QM.Hubbard.interaction_eta`, `QM.Hubbard.number_eta`, `QM.Hubbard.hamiltonian_eta`, `QM.Hubbard.grand_eta`, `QM.Hubbard.grand_etaMinus`, `QM.Hubbard.half_filling_symmetry`, `QM.Hubbard.eta_commutator`, `QM.Hubbard.eta_ladder`, `QM.Hubbard.etaZ_plus`, `QM.Hubbard.etaZ_minus`, `QM.Hubbard.etaZ_conserved`, `QM.Hubbard.etaSq_conserved`, `QM.Hubbard.raised_eigen`, `QM.Hubbard.raised_iterate`, `QM.Hubbard.stationary_phase`, `QM.Hubbard.number_tower`, `QM.Hubbard.interaction_tower`, `QM.Hubbard.kinetic_tower`, `QM.Hubbard.energy_tower`, `QM.Hubbard.grand_tower`, `QM.Hubbard.evolve_tower`, `QM.Hubbard.lower_tower`, `QM.Hubbard.eta_pairing`, `QM.Hubbard.tower_norm_sq`, `QM.Hubbard.tower_zero_iff`, `QM.Hubbard.tower_nonzero`, `QM.Hubbard.tower_orthogonal`, `QM.Hubbard.etaState_norm`, `QM.Hubbard.etaState_orthonormal`, `QM.Hubbard.etaState_number`, `QM.Hubbard.etaState_pairs`, `QM.Hubbard.etaState_energy`, `QM.Hubbard.weighted_pairing`, `QM.Hubbard.weighted_exchange`, `QM.Hubbard.doublon_tower`, `QM.Hubbard.remove_tower`, `QM.Hubbard.Moments.mass_step`, `QM.Hubbard.Moments.density_step`, `QM.Hubbard.Moments.joint_step`, `QM.Hubbard.Moments.coherence_step`, `QM.Hubbard.Moments.density_identity`, `QM.Hubbard.Moments.pair_identities`, `QM.Hubbard.Moments.density_state`, `QM.Hubbard.Moments.joint_state`, `QM.Hubbard.Moments.coherence_state`, `QM.Hubbard.joint_projection`, `QM.Hubbard.etaState_doublon`, `QM.Hubbard.etaState_occupations`, `QM.Hubbard.etaState_joint`, `QM.Hubbard.etaState_correlation`, `QM.Hubbard.etaState_correlation_norm`, `QM.Hubbard.half_filled_correlation`, `QM.Hubbard.spinUnit_bracket`, `QM.Hubbard.spinUnit_electronic`, `QM.Hubbard.spinUnit_hamiltonian`, `QM.Hubbard.spinUnit_grand`, `QM.Hubbard.spin_ladder`, `QM.Hubbard.spinZ_plus`, `QM.Hubbard.spinZ_minus`, `QM.Hubbard.spinZ_conserved`, `QM.Hubbard.spinSq_conserved`, `QM.Hubbard.electronic_spin`, `QM.Hubbard.grand_spin`, `QM.Hubbard.spinUnit_eta`, `QM.Hubbard.casimir_selfAdjoint`, `QM.Hubbard.spinSq_selfAdjoint`, `QM.Hubbard.etaSq_selfAdjoint`, `QM.Hubbard.spin_tower`, `QM.Hubbard.etaState_singlet`, `QM.Hubbard.etaSq_tower`, `QM.Hubbard.etaState_pseudospin`

### fermion.dimer · Two electrons on two sites

The two-electron sector is six-dimensional. The hopping and onsite interaction preserve a triplet with zero energy and an independent singlet sector. Lean identifies the complete singlet block with the two-boson dimer, including its dynamics and site-resolved pair probabilities. The singlet levels are U and (U ± √(U²+16t²))/2. For t ≠ 0 there is a unique ground ray. At positive U the gap J to the triplets satisfies 0 ≤ 4t²/U − J ≤ 16t⁴/U³. This error estimate and the variational equality condition are independent derivations.

Real hopping and uniform onsite coupling. The two columns interleave in the text extraction. The CAR ordering fixes the basis signs. The isometry between sectors and exact time-dependent readouts are additional derivations.

[S. A. Jafari, 0807.4878.txt, lines 342–409](https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/0807.4878.txt#L342-L409) · [arXiv 0807.4878](https://arxiv.org/abs/0807.4878)

`QM.Hubbard.Dimer.hermitian`, `QM.Hubbard.Dimer.cfg_card`, `QM.Hubbard.Dimer.cfg_injective`, `QM.Hubbard.Dimer.e_orthonormal`, `QM.Hubbard.Dimer.e_sector`, `QM.Hubbard.Dimer.span_two`, `QM.Hubbard.Dimer.expanded`, `QM.Hubbard.Dimer.state_sector`, `QM.Hubbard.Dimer.sector_state`, `QM.Hubbard.Dimer.state_norm_sq`, `QM.Hubbard.Dimer.state_injective`, `QM.Hubbard.Dimer.evenOdd_norm`, `QM.Hubbard.Dimer.triplets_inner`, `QM.Hubbard.Dimer.orthogonal`, `QM.Hubbard.Dimer.wedge_action`, `QM.Hubbard.Dimer.interaction_e`, `QM.Hubbard.Dimer.H_apply`, `QM.Hubbard.Dimer.H_singlet`, `QM.Hubbard.Dimer.H_plus`, `QM.Hubbard.Dimer.H_minus`, `QM.Hubbard.Dimer.H_triplets`, `QM.Hubbard.Dimer.H_evenOdd`, `QM.Hubbard.Dimer.H_state`, `QM.Hubbard.Dimer.spinSq_evenOdd`, `QM.Hubbard.Dimer.spinZ_triplets`, `QM.Hubbard.Dimer.spinSq_triplets`, `QM.Hubbard.Dimer.spinSq_state`, `QM.Hubbard.Dimer.singlet_iff`, `QM.Hubbard.Dimer.triplet_iff`, `QM.Hubbard.Dimer.triplet_energy`, `QM.Hubbard.Dimer.encode_state`, `QM.Hubbard.Dimer.encode_inner`, `QM.Hubbard.Dimer.encode_norm`, `QM.Hubbard.Dimer.encode_injective`, `QM.Hubbard.Dimer.singlet_range`, `QM.Hubbard.Dimer.mem_singlets`, `QM.Hubbard.Dimer.singletMap_bijective`, `QM.Hubbard.Dimer.equivalence_apply`, `QM.Hubbard.Dimer.encode_core`, `QM.Hubbard.Dimer.encode_hamiltonian`, `QM.Hubbard.Dimer.encode_eigen`, `QM.Hubbard.Dimer.encode_branch`, `QM.Hubbard.Dimer.encode_minus`, `QM.Hubbard.Dimer.encode_flow`, `QM.Hubbard.Dimer.triplet_flow`, `QM.Hubbard.Dimer.singlet_flow`, `QM.Hubbard.Dimer.flow_state`, `QM.Hubbard.Dimer.flow_separated`, `QM.Hubbard.Dimer.pair_superposition`, `QM.Hubbard.Dimer.pair_transfer`, `QM.Hubbard.Dimer.revival`, `QM.Hubbard.Dimer.doublon_e`, `QM.Hubbard.Dimer.left_weight`, `QM.Hubbard.Dimer.right_weight`, `QM.Hubbard.Dimer.encode_measurements`, `QM.Hubbard.Dimer.singlet_statistics`, `QM.Hubbard.Dimer.singlet_suppression`, `QM.Hubbard.Dimer.pair_superposition_statistics`, `QM.Hubbard.Dimer.singlet_equations`, `QM.Hubbard.Dimer.singlet_energy_iff`, `QM.Hubbard.Dimer.singlet_levels`, `QM.Hubbard.Dimer.nonzero_singlet`, `QM.Hubbard.Dimer.zero_energy`, `QM.Hubbard.Dimer.two_energy_iff`, `QM.Hubbard.Dimer.triplet_iff_zero`, `QM.Hubbard.Dimer.exchange_eq`, `QM.Hubbard.Dimer.levels`, `QM.Hubbard.Dimer.exchange_nonneg`, `QM.Hubbard.Dimer.upper_nonneg`, `QM.Hubbard.Dimer.exchange_pos`, `QM.Hubbard.Dimer.upper_pos`, `QM.Hubbard.Dimer.ground_energy`, `QM.Hubbard.Dimer.first_excited`, `QM.Hubbard.Dimer.exchange_remainder`, `QM.Hubbard.Dimer.exchange_upper`, `QM.Hubbard.Dimer.exchange_approximation`, `QM.Hubbard.Dimer.exchange_strict`, `QM.Hubbard.Dimer.gap_split`, `QM.Hubbard.Dimer.gap_pos`, `QM.Hubbard.Dimer.groundVector_singlet`, `QM.Hubbard.Dimer.groundVector_energy`, `QM.Hubbard.Dimer.groundVector_norm`, `QM.Hubbard.Dimer.groundVector_ne_zero`, `QM.Hubbard.Dimer.ground_ray`, `QM.Hubbard.Dimer.ground_norm`, `QM.Hubbard.Dimer.ground_singlet`, `QM.Hubbard.Dimer.ground_eigenvector`, `QM.Hubbard.Dimer.groundVector_doublon`, `QM.Hubbard.Dimer.ground_doublon`, `QM.Hubbard.Dimer.ground_pair_weight`, `QM.Hubbard.Dimer.ground_pair_bound`, `QM.Hubbard.Dimer.remainder_nonneg`, `QM.Hubbard.Dimer.form_identity`, `QM.Hubbard.Dimer.variational_identity`, `QM.Hubbard.Dimer.variational_bound`, `QM.Hubbard.Dimer.mean_ground`, `QM.Hubbard.Dimer.least_mean`, `QM.Hubbard.Dimer.minimizing_iff`

### fermion.exchange_gate · Exchange of two spin qubits

SWAP exchanges two qubits and its square root can entangle them. Lean constructs an exact square root and SWAP pulse in the full two-site Fermi–Hubbard model. For hopping √3 ε, coupling 4 ε and ε > 0, the register returns with no onsite pairs at time πℏ/(4 ε). At twice this time the spins are exchanged. Lean also derives the effective spin exchange evolution at large positive repulsion. The operator error bound on the time scale ℏU/(4t²) tends to zero for fixed nonzero hopping. This yields limiting SWAP and square-root gates for an entire input register.

The authors motivate the exchange gate, later studying a Heisenberg model. The full Hubbard pulse, timing and zero final pair probability are derived here. The register has one electron per site. No assumption of zero intermediate pair probability is used.

[J. R. Taylor, N. L. Foulk and S. Das Sarma, main.tex, lines 40–42](https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-15177/tex/2307-15177v2/main.tex#L40-L42) · [arXiv 2307.15177](https://arxiv.org/abs/2307.15177)

`QM.Hubbard.Dimer.register_state`, `QM.Hubbard.Dimer.register_sector`, `QM.Hubbard.Dimer.register_doublon`, `QM.Hubbard.Dimer.register_iff`, `QM.Hubbard.Dimer.register_norm`, `QM.Hubbard.Dimer.swapBits_apply`, `QM.Hubbard.Dimer.sqrtSwap_apply`, `QM.Hubbard.Dimer.swapBits_sq`, `QM.Hubbard.Dimer.sqrtSwap_sq`, `QM.Hubbard.Dimer.sqrtSwap_bijective`, `QM.Hubbard.Dimer.quarter_state`, `QM.Hubbard.Dimer.sqrtSwap_pulse`, `QM.Hubbard.Dimer.swap_pulse`, `QM.Hubbard.Dimer.no_leakage`, `QM.Hubbard.Dimer.sqrtSwap_norm`, `QM.Hubbard.Dimer.exchangeGate_apply`, `QM.Hubbard.Dimer.splitProjection_projection`, `QM.Hubbard.Dimer.splitProjection_apply`, `QM.Hubbard.Dimer.splitProjection_norm`, `QM.Hubbard.Dimer.effective_hermitian`, `QM.Hubbard.Dimer.effective_distance`, `QM.Hubbard.Dimer.effective_singlet`, `QM.Hubbard.Dimer.effective_triplets`, `QM.Hubbard.Dimer.spectator_triplet`, `QM.Hubbard.Dimer.register_split`, `QM.Hubbard.Dimer.register_swapBits`, `QM.Hubbard.Dimer.overlap_inner`, `QM.Hubbard.Dimer.overlap_norm`, `QM.Hubbard.Dimer.effective_register`, `QM.Hubbard.Dimer.spectator_stationary`, `QM.Hubbard.Dimer.effective_flow`, `QM.Hubbard.Dimer.effective_error_identity`, `QM.Hubbard.Dimer.highPart_eigen`, `QM.Hubbard.Dimer.highPart_eq`, `QM.Hubbard.Dimer.lowPart_eigen`, `QM.Hubbard.Dimer.highPart_norm_sq`, `QM.Hubbard.Dimer.split_flow_difference`, `QM.Hubbard.Dimer.matched_error`, `QM.Hubbard.Dimer.matched_error_sq`, `QM.Hubbard.Dimer.highPart_bound`, `QM.Hubbard.Dimer.matched_bound`, `QM.Hubbard.Dimer.exchange_phase_bound`, `QM.Hubbard.Dimer.spin_approximation`, `QM.Hubbard.Dimer.spin_approximation_window`, `QM.Hubbard.Dimer.pulse_apply`, `QM.Hubbard.Dimer.scaled_phase`, `QM.Hubbard.Dimer.ideal_apply`, `QM.Hubbard.Dimer.ideal_scaled`, `QM.Hubbard.Dimer.pulse_bound`, `QM.Hubbard.Dimer.pulse_uniform`, `QM.Hubbard.Dimer.pulse_limit`, `QM.Hubbard.Dimer.ideal_swap`, `QM.Hubbard.Dimer.ideal_sqrtSwap`, `QM.Hubbard.Dimer.strong_repulsion_swap`, `QM.Hubbard.Dimer.strong_repulsion_sqrtSwap`

### fermion.exchange_chsh · A spin correlation test in Fock space

An exchange pulse on two initially opposite spins and two onsite rotations prepare a Bell pair. Four spin-analyzer settings on the two sites yield CHSH equal to 2√2, excluding the local model bounded by 2. With the final corrections exact, the violation persists under simultaneous input norm error ≤ 1/100, hopping and interaction pulse-area errors each ≤ ℏ/100 and four analyzer chord errors each ≤ 1/20.

The source supplies the classical test. The Hubbard implementation is derived independently from the fermionic operators and uses the swapped order of Alice’s settings. The binary measurements cover all of Fock space, assigning the negative output to empty and doubly occupied sites without postselection.

[P. Rocchietti March, lez25_260521.tex, lines 58–61](https://github.com/pirosapphic/latex_notes/blob/5b3a4313631d4217d963dd32aed03a380ee3fe99/LT_courses/mq2/latex_source/lessons/lez25_260521.tex#L58-L61)

`QM.Hubbard.flip_sq`, `QM.Hubbard.flip_projection`, `QM.Hubbard.flip_triple`, `QM.Hubbard.flip_twice_right`, `QM.Hubbard.localUnit_star`, `QM.Hubbard.localUnit_mul`, `QM.Hubbard.localUnit_commute_right`, `QM.Hubbard.localUnit_commute`, `QM.Hubbard.localUnit_number`, `QM.Hubbard.localSpin_star`, `QM.Hubbard.localSpin_commute`, `QM.Hubbard.localSpin_number`, `QM.Hubbard.localUnit_spin`, `QM.Hubbard.localSpin_mul`, `QM.Hubbard.localSpin_projection`, `QM.Hubbard.localSpin_one`, `QM.Hubbard.localSpin_one_ket`, `QM.Hubbard.localSpin_inactive`, `QM.Hubbard.onsite_inactive`, `QM.Hubbard.onsite_one`, `QM.Hubbard.onsite_star`, `QM.Hubbard.onsite_mul`, `QM.Hubbard.onsite_unitary`, `QM.Hubbard.onsite_commute`, `QM.Hubbard.onsite_number`, `QM.Hubbard.spinEvent_true`, `QM.Hubbard.spinEvent_false`, `QM.Hubbard.spinEvent_projection`, `QM.Hubbard.spinEvent_commute`, `QM.Hubbard.spinCoincidence_projection`, `QM.Hubbard.spinCoincidence_comm`, `QM.Hubbard.spin_no_signalling`, `QM.Hubbard.spin_weights_sum`, `QM.Hubbard.Dimer.register_sum`, `QM.Hubbard.Dimer.left_flip`, `QM.Hubbard.Dimer.right_flip`, `QM.Hubbard.Dimer.left_unit`, `QM.Hubbard.Dimer.right_unit`, `QM.Hubbard.Dimer.left_spin`, `QM.Hubbard.Dimer.right_spin`, `QM.Hubbard.Dimer.matrix_entry`, `QM.Hubbard.Dimer.left_register`, `QM.Hubbard.Dimer.right_register`, `QM.Hubbard.Dimer.joint_register`, `QM.Hubbard.Dimer.left_onsite`, `QM.Hubbard.Dimer.right_onsite`, `QM.Hubbard.Dimer.joint_onsite`, `QM.Hubbard.Dimer.upDown_register`, `QM.Hubbard.Dimer.upDown_product`, `QM.Hubbard.Dimer.sqrtSwap_entangles`, `QM.Hubbard.Dimer.phase_identity`, `QM.Hubbard.Dimer.leftPhase_unitary`, `QM.Hubbard.Dimer.rightFlip_unitary`, `QM.Hubbard.Dimer.correction`, `QM.Hubbard.Dimer.correct_unitary`, `QM.Hubbard.Dimer.correct_register`, `QM.Hubbard.Dimer.prepare_unitary`, `QM.Hubbard.Dimer.prepare_phi`, `QM.Hubbard.Dimer.prepare_norm`, `QM.Hubbard.Dimer.prepare_entangled`, `QM.Hubbard.Dimer.left_readout`, `QM.Hubbard.Dimer.right_readout`, `QM.Hubbard.Dimer.jointEvent_projection`, `QM.Hubbard.Dimer.jointEvent_register`, `QM.Hubbard.Dimer.clicks_normalized`, `QM.Hubbard.Dimer.clicks_eq`, `QM.Hubbard.Dimer.joint_probability`, `QM.Hubbard.Dimer.unbiased`, `QM.Hubbard.Dimer.readout_eq`, `QM.Hubbard.Dimer.chsh_exact`, `QM.Hubbard.Dimer.chsh_violation`, `QM.Hubbard.Dimer.no_local_model`, `QM.Hubbard.square_weight`, `QM.Hubbard.square_norm_bound`, `QM.Hubbard.square_projection_norm`, `QM.Hubbard.projection_norm`, `QM.Hubbard.analyzer_dichotomic`, `QM.Hubbard.analyzer_formula`, `QM.Hubbard.analyzer_sub`, `QM.Hubbard.chord_nonneg`, `QM.Hubbard.chord_sq`, `QM.Hubbard.analyzer_sub_square`, `QM.Hubbard.analyzer_distance`, `QM.Hubbard.correlation_inner`, `QM.Hubbard.analyzer_error`, `QM.Hubbard.correlation_error`, `QM.Hubbard.score_error`, `QM.Hubbard.Dimer.move_bound`, `QM.Hubbard.Dimer.interaction_bound`, `QM.Hubbard.Dimer.H_sub`, `QM.Hubbard.Dimer.H_distance`, `QM.Hubbard.Dimer.H_scaled`, `QM.Hubbard.Dimer.pulse_areas`, `QM.Hubbard.Dimer.area_error`, `QM.Hubbard.Dimer.prepared_norm`, `QM.Hubbard.Dimer.preparation_error`, `QM.Hubbard.Dimer.ideal_score`, `QM.Hubbard.Dimer.state_setting_error`, `QM.Hubbard.Dimer.calibration_error`, `QM.Hubbard.Dimer.robust_violation`, `QM.Hubbard.Dimer.explicit_tolerance`, `QM.Hubbard.Dimer.excludes_local_model`

## Instrument

### instrument.effects · effects and instruments

The probability of each outcome is the trace pairing with its POVM effect. The square-root instrument preserves the total trace after summing over outcomes and is realized by a projective readout on an enlarged space.

The passage defines implementation by the adjoint effect at the identity. Lean proves the trace identity on trace-class inputs for a finite outcome set. General POVMs need not be repeatable. The archived HTML carries no verified arXiv version.

[P. Jokinen et al., 2406.07305v1.html](https://github.com/G4ng-of-Four/arxiv-search-engine/blob/8505b29f971f228e5f94b8e92ad3fe9093bf514a/candidate_corpus/html/2406.07305v1.html) · [arXiv 2406.07305](https://arxiv.org/abs/2406.07305) · Archived HTML locator `#S4.p5.16`

`QM.Dilation.Observable.branch_trace`, `QM.Dilation.Observable.branch_born`, `QM.Dilation.Observable.trace_preserving`, `QM.Dilation.Observable.implemented`

### instrument.sequential_effect · Lüders operation and dual effect

For a POVM outcome with effect A, the square-root branch acts as √A ρ √A. A subsequent effect B yields the joint effect √A B √A by trace duality.

The source treats finite dimensions. The Lean square-root instrument uses a finite outcome set, bounded effects and trace-class inputs on a complex Hilbert space. Normalizing a conditional branch requires positive probability. The archived directory suffix is not independently verified version evidence.

[S. Gudder, 2307.16327v1.tex, lines 207–219](https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-16327/tex/2307-16327v1/2307.16327v1.tex#L207-L219) · [arXiv 2307.16327](https://arxiv.org/abs/2307.16327)

`QM.Dilation.Observable.branch_operator`, `QM.Dilation.Observable.branch_trace`, `QM.Dilation.Observable.joint_rule`

## Openstax

### openstax.position · Position density

In one dimension the position probability is the integral of the squared modulus of the spatial wave function over the measured set.

The spectral measure agrees with the squared-modulus measure on the entire Hilbert space. Probability one requires unit norm. The statement uses a measurable set in place of an infinitesimal interval.

[Samuel J. Ling, Jeff Sanny, William Moebs and contributors, index.cnxml, lines 29–31](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58576/index.cnxml#L29-L31)

`QM.Wave.position_measure`

### openstax.uncertainty · Position–momentum uncertainty

The product of the standard deviations of position and momentum is at least ℏ/2.

A unit vector on the real line must be in the domains of both operators. The weak commutator argument does not assume membership in either operator product domain.

[Samuel J. Ling, Jeff Sanny, William Moebs and contributors, index.cnxml, lines 25–29](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58578/index.cnxml#L25-L29)

`QM.Wave.FreeParticle.heisenberg_full`

### openstax.well · Particle in an infinite square well

The Dirichlet boundary conditions give energies π²ℏ²n²/(2mL²) for n ≥ 1. The sine eigenfunctions form a complete family.

Positive width and mass. Lean uses n + 1 for the textbook mode number. Completeness is a separate mathematical step beyond identifying the levels.

[Samuel J. Ling, Jeff Sanny, William Moebs and contributors, index.cnxml, lines 45–60](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58580/index.cnxml#L45-L60)

`QM.Wave.Well.energy_formula`, `QM.Wave.Well.complete`

### openstax.barrier · Tunnelling through a rectangular barrier

The transmission probability below the barrier is the reciprocal of one plus a positive energy-dependent coefficient times the squared hyperbolic sine of the attenuation constant times width.

The incident energy satisfies 0 < E < V₀. The large-width approximation follows as a limit, independently of the exact matching equation.

[Samuel J. Ling, Jeff Sanny, William Moebs and contributors, index.cnxml, lines 97–107](https://github.com/openstax/osbooks-university-physics-bundle/blob/12ebc76dc68a2026b8f6a7b876234d438568836d/modules/m58582/index.cnxml#L97-L107)

`QM.Scattering.Problem.transmission_below`, `QM.Scattering.Problem.thick_asymptotic`, `QM.Scattering.Problem.reflection_add_transmission`

## Certik

### certik.canonical · Canonical partition function

Summing the Boltzmann weights of the levels, counting multiplicity, gives Z. The Helmholtz free energy is −kT log Z.

Finite nonempty state space, Hermitian Hamiltonian and positive temperature and Boltzmann constant.

[Ondřej Čertík and contributors, statmech.rst, lines 16–30](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/statmech/statmech.rst#L16-L30)

`QM.Thermal.partition_sum`, `QM.Thermal.helmholtz_partition`

### certik.fermi · Fermionic grand potential

Every single-particle eigenmode contributes a factor 1 + exp(−β(E−μ)) to the grand partition function. Taking the logarithm produces a sum over modes.

Finite one-particle spectrum and independent occupations. The displayed grand potential divides by β and thus assumes β ≠ 0. The subsequent Thomas–Fermi approximation needs additional hypotheses.

[Ondřej Čertík and contributors, fermi.rst, lines 4–16](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/fermi.rst#L4-L16)

`QM.Thermal.Fermi.grand_log_sum`, `QM.Thermal.Fermi.grand_partition_product`

### certik.creation · Bosonic commutation relation

A creation operator and an annihilation operator in the same mode contribute the identity to the commutator in annihilation-first order. Different modes commute.

Finitely many modes. The core identity extends to the joint domain of both products of the closed operators. No continuum normalization is inferred.

[Ondřej Čertík and contributors, qft.rst, lines 1771–1775](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/qft.rst#L1771-L1775)

`QM.Boson.ccr`, `QM.Boson.ccr_closed`

### certik.car · Fermionic anticommutation relation

The mixed fermionic anticommutator equals the identity in the same mode and vanishes across distinct modes.

Finite ordered mode set in the occupation representation. Continuous momentum labels require a distributional interpretation.

[Ondřej Čertík and contributors, qft.rst, lines 1796–1800](https://github.com/certik/theoretical-physics/blob/58db800854ca2069794a2664aa1cebfb8b8e10db/src/quantum/qft.rst#L1796-L1800)

`QM.Fermion.car_mixed`

## States

### states.ensemble · Density operator of an ensemble

The sum of the weighted rank-one projectors defines a density operator. Its Born probabilities are the corresponding sums of pure-state probabilities. Removing finitely many retained terms leaves a trace norm equal to the probability of all omitted terms. Conversely, applying the square root of a density operator to any Hilbert basis gives a decomposition after normalizing the nonzero columns. Every projection-valued spectral measure has a probability law in this state. For two states diagonal in one complete orthonormal basis, the trace norm of their difference equals the sum of the absolute population differences.

Unit vectors and nonnegative weights summing to one. The source treats a finite ensemble. Lean also proves trace-norm convergence and an error bound for any bounded readout, with no orthogonality requirement. In an energy basis a diagonal ensemble commutes with the evolution.

[Lidar, reformatted TeX, ToOQS_lectures.tex, lines 766–797](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L766-L797) · [arXiv 1902.00967](https://arxiv.org/abs/1902.00967)

`QM.Ensemble.term_norm`, `QM.Ensemble.mixture_hasSum`, `QM.Ensemble.operator_hasSum`, `QM.Ensemble.mixture_nonneg`, `QM.Ensemble.trace_pairing`, `QM.Ensemble.mixture_trace`, `QM.Ensemble.state_born`, `QM.Ensemble.mixture_norm`, `QM.Ensemble.truncation_error`, `QM.Ensemble.truncation_readout`, `QM.Ensemble.operator_apply`, `QM.Ensemble.operator_mode`, `QM.Ensemble.ext_modes`, `QM.Ensemble.commute_diagonal`, `QM.Ensemble.commute_evolve`, `QM.Ensemble.commute_energy`, `QM.Ensemble.unit_direction`, `QM.Ensemble.column_eq`, `QM.Ensemble.mass_nonneg`, `QM.Ensemble.mass_sum`, `QM.Ensemble.decomposition`, `QM.Ensemble.state_eq`, `QM.Ensemble.trace_event`, `QM.Ensemble.sum_law_apply`, `QM.Ensemble.law_exists`, `QM.Ensemble.law_apply`, `QM.Ensemble.law_real`, `QM.Ensemble.law_state`, `QM.Ensemble.sub_mode`, `QM.Ensemble.abs_difference`, `QM.Ensemble.diagonal_distance`, `QM.Ensemble.distance_to_mode`

## Open

### open.evolution · Lindblad master equation and channel semigroup

The master equation has a unique solution. For nonnegative times the exponential is a completely positive trace-preserving semigroup. The proof controls the second-order trace defect in the elementary Kraus step and passes to the limit in operator norm.

Finite-dimensional Hilbert space with a fixed Hermitian Hamiltonian, positive ℏ and a finite family of jumps. The generator is the physical input. Existence of a linear inverse does not imply that the inverse is a quantum channel.

[Lidar, reformatted TeX, ToOQS_lectures.tex, lines 2651–2761](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L2651-L2761) · [arXiv 1902.00967](https://arxiv.org/abs/1902.00967)

`QM.Lindblad.product_limit`, `QM.Lindblad.cp_iff`, `QM.Lindblad.cp_closed`, `QM.Lindblad.cp_one`, `QM.Lindblad.cp_mul`, `QM.Lindblad.cp_pow`, `QM.Lindblad.cp_add`, `QM.Lindblad.cp_scale`, `QM.Lindblad.cp_sum`, `QM.Lindblad.sandwich_apply`, `QM.Lindblad.cp_sandwich`, `QM.Lindblad.cp_exponential`, `QM.Lindblad.Model.loss_adjoint`, `QM.Lindblad.Model.gain_apply`, `QM.Lindblad.Model.drift_adjoint`, `QM.Lindblad.Model.drift_sum`, `QM.Lindblad.Model.generator_apply`, `QM.Lindblad.Model.generator_eq`, `QM.Lindblad.Model.gain_trace`, `QM.Lindblad.Model.generator_trace`, `QM.Lindblad.Model.gain_cp`, `QM.Lindblad.Model.step_cp`, `QM.Lindblad.Model.step_apply`, `QM.Lindblad.Model.step_expansion`, `QM.Lindblad.Model.step_trace`, `QM.Lindblad.Model.step_zero`, `QM.Lindblad.Model.scaled_step_derivative`, `QM.Lindblad.Model.step_derivative`, `QM.Lindblad.Model.flow_zero`, `QM.Lindblad.Model.flow_add`, `QM.Lindblad.Model.flow_derivative`, `QM.Lindblad.Model.master_equation`, `QM.Lindblad.Model.solution_unique`, `QM.Lindblad.Model.flow_eq`, `QM.Lindblad.Model.existsUnique_solution`, `QM.Lindblad.Model.trace_constant`, `QM.Lindblad.Model.flow_trace`, `QM.Lindblad.Model.flow_tp`, `QM.Lindblad.Model.step_limit`, `QM.Lindblad.Model.flow_cp`, `QM.Lindblad.Model.channel_apply`, `QM.Lindblad.Model.channel_state`, `QM.Lindblad.Model.channel_zero`, `QM.Lindblad.Model.semigroup`, `QM.Lindblad.Model.state_add`, `QM.Lindblad.Model.flow_fixed_iff`, `QM.Lindblad.Model.forward_fixed_iff`, `QM.Lindblad.Model.stationary_iff`, `QM.Lindblad.Model.remote_marginal`

### open.steady · Stationary state existence

Every such generator has a positive trace-one zero mode. Its density matrix is invariant for all nonnegative times.

Nonempty finite basis and time-independent Lindblad dynamics. Lean uses compactness, convex separation and a derivative at time zero. No uniqueness claim is made. This treats the time-independent lemma in the appendix.

[Chen et al., extracted text, 2401.00131v3.txt, lines 1148–1150](https://github.com/NibidaGhimire/nexus/blob/f95ccef6e4fca9de62a5e7819ffac81142f32601/detection/arxiv_texts/2401.00131v3.txt#L1148-L1150) · [arXiv 2401.00131](https://arxiv.org/abs/2401.00131)

`QM.Lindblad.states_compact`, `QM.Lindblad.states_convex`, `QM.Lindblad.Model.exists_stationary`, `QM.Lindblad.Model.stationary_iff`

### open.observables · Heisenberg equation for open systems

The trace dual evolves observables by the adjoint Lindblad generator, fixes the identity and transports a finite POVM to a measurement with the same outcome distribution on the input state. The observable equation gives the rate of change of each probability.

A single finite-dimensional system with finitely many jumps and explicit ℏ. The source supplies the Heisenberg generator. The extension to outcome statistics preserves the classical record and makes no assertion of equality between conditional quantum states.

[Roon and Sims, archived TeX, source0.tex, lines 196–204](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/158230/source0.tex#L196-L204) · [arXiv 2404.17577v1](https://arxiv.org/abs/2404.17577v1)

`QM.Lindblad.duality`, `QM.Lindblad.dualAt_one`, `QM.Lindblad.dualAt_mul`, `QM.Lindblad.Model.generator_duality`, `QM.Lindblad.Model.heisenberg_eq`, `QM.Lindblad.Model.heisenberg_one`, `QM.Lindblad.Model.flow_duality`, `QM.Lindblad.Model.observable_zero`, `QM.Lindblad.Model.observable_one`, `QM.Lindblad.Model.observable_add`, `QM.Lindblad.Model.observable_derivative`, `QM.Lindblad.Model.observable_derivative'`, `QM.Lindblad.Model.conserved_iff`, `QM.Lindblad.Model.pullback_mat`, `QM.Lindblad.Model.pullback_born`, `QM.Lindblad.Model.pullback_record`, `QM.Lindblad.Model.weight_eq`, `QM.Lindblad.Model.weight_derivative`, `QM.Lindblad.Model.conserved_measure`

### open.dephasing · Pure dephasing

Pure dephasing keeps both populations fixed and damps the off-diagonal terms by exp(−γt). At positive rate its stationary density matrices are exactly the diagonal ones.

Qubit, zero Hamiltonian and t ≥ 0. The formalization uses the decay constant of the coherence, twice the rate multiplying ZρZ−ρ in the source. At zero rate every state is stationary.

[Lidar, reformatted TeX, ToOQS_lectures.tex, lines 2795–2828](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L2795-L2828) · [arXiv 1902.00967](https://arxiv.org/abs/1902.00967)

`QM.Lindblad.Phase.generator`, `QM.Lindblad.Phase.offDiag_mode`, `QM.Lindblad.Phase.diagonal_fixed`, `QM.Lindblad.Phase.flow_eq`, `QM.Lindblad.Phase.channel_eq`, `QM.Lindblad.Phase.zero_rate`, `QM.Lindblad.Phase.stationary_iff`

### open.emission · Spontaneous emission and photon counting

The excited population falls by exp(−γt), the coherence by exp(−γt/2). The emission probability plus the final excitation probability equals the initial excitation probability. Positive damping has the ground state as its unique steady state. In the same Markov model, the exact probability of passing every excited-state check at n equally spaced positive intervals over duration t is exp(−γt) for all n ≥ 1. This monitoring prediction is derived here.

Qubit, zero Hamiltonian, a single lowering jump with amplitude √γ and γ ≥ 0. The two Kraus branches give an idealized record with no re-excitation. Uniqueness and relaxation require γ > 0.

[Lidar, reformatted TeX, ToOQS_lectures.tex, lines 2834–2873](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L2834-L2873) · [arXiv 1902.00967](https://arxiv.org/abs/1902.00967)

`QM.Lindblad.state_limit_iff`, `QM.Lindblad.Model.flow_eigenvector`, `QM.Lindblad.Model.flow_real_mode`, `QM.Lindblad.Model.real_mode_decay`, `QM.Lindblad.Model.attracts_unique`, `QM.Lindblad.Damping.generator`, `QM.Lindblad.Damping.ground_mat`, `QM.Lindblad.Damping.split`, `QM.Lindblad.Damping.ground_stationary`, `QM.Lindblad.Damping.excess_mode`, `QM.Lindblad.Damping.transverse_mode`, `QM.Lindblad.Damping.flow_split`, `QM.Lindblad.Damping.flow_eq`, `QM.Lindblad.Damping.channel_apply`, `QM.Lindblad.Damping.population`, `QM.Lindblad.Damping.coherence`, `QM.Lindblad.Damping.relaxes`, `QM.Lindblad.Damping.stationary_iff`, `QM.Lindblad.basis_mat`, `QM.Lindblad.readout_eq`, `QM.Lindblad.Damping.probability_mem`, `QM.Lindblad.Damping.click_sq`, `QM.Lindblad.Damping.quiet_sq`, `QM.Lindblad.Damping.complete`, `QM.Lindblad.Damping.emitted`, `QM.Lindblad.Damping.kraus`, `QM.Lindblad.Damping.survival`, `QM.Lindblad.Damping.emission`, `QM.Lindblad.Damping.population_balance`, `QM.Lindblad.Damping.excited_probability`, `QM.Lindblad.Damping.monitored_excited`, `QM.Lindblad.Damping.excited_escape`, `QM.Lindblad.Damping.no_freezing`

### open.generator · Finite-dimensional generator theorem

A linear generator gives completely positive trace-preserving exponentials for all forward times exactly when it has Lindblad form. One may choose a traceless Hamiltonian and at most d² traceless jumps. At fixed ℏ this convention determines the Hamiltonian and completely positive gain map uniquely.

Nonempty finite basis and time-independent complex linear generator. The condition is tested on its exponential. The uniqueness statement concerns the gain map and allows different lists of jumps.

[Costa Rico, Gondolf and Möbus, archived TeX, source0.tex, lines 194–205](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/190307/source0.tex#L194-L205) · [arXiv 2512.04066v2](https://arxiv.org/abs/2512.04066v2)

`QM.Lindblad.channel_generator_iff`, `QM.Lindblad.gksl`, `QM.Lindblad.Structure.choi_apply`, `QM.Lindblad.Structure.choi_injective`, `QM.Lindblad.Structure.omega_apply`, `QM.Lindblad.Structure.omega_adjoint`, `QM.Lindblad.Structure.choi_left`, `QM.Lindblad.Structure.choi_right_adjoint`, `QM.Lindblad.Structure.mul_omega`, `QM.Lindblad.Structure.omega_sq`, `QM.Lindblad.Structure.line_adjoint`, `QM.Lindblad.Structure.complement_adjoint`, `QM.Lindblad.Structure.line_mul_omega`, `QM.Lindblad.Structure.complement_mul_omega`, `QM.Lindblad.Structure.complement_sq`, `QM.Lindblad.Structure.tangent_conditions`, `QM.Lindblad.Structure.column_split`, `QM.Lindblad.Structure.driftOf_choi`, `QM.Lindblad.Structure.noise_choi`, `QM.Lindblad.Structure.noise_cp`, `QM.Lindblad.Structure.drift_noise`, `QM.Lindblad.Structure.noise_kraus`, `QM.Lindblad.Structure.drift_noise_apply`, `QM.Lindblad.Structure.drift_sum`, `QM.Lindblad.Structure.energy_hermitian`, `QM.Lindblad.Structure.recover_drift`, `QM.Lindblad.Structure.recover_generator`, `QM.Lindblad.Structure.represent`, `QM.Lindblad.Structure.conditions_of_exponential`, `QM.Lindblad.Structure.conditions_of_model`, `QM.Lindblad.Structure.exponential_iff`, `QM.Lindblad.Structure.trace_choi_left`, `QM.Lindblad.Structure.trace_column`, `QM.Lindblad.Structure.trace_energy`, `QM.Lindblad.Structure.contract_noise`, `QM.Lindblad.Structure.contract_kraus`, `QM.Lindblad.Structure.trace_kraus`, `QM.Lindblad.Structure.represent_traceless`, `QM.Lindblad.Structure.contract_add`, `QM.Lindblad.Structure.contract_left`, `QM.Lindblad.Structure.contract_adjoint`, `QM.Lindblad.Structure.trace_drift`, `QM.Lindblad.Structure.contract_generator`, `QM.Lindblad.Structure.trace_contract_generator`, `QM.Lindblad.Structure.drift_unique`, `QM.Lindblad.Structure.gain_unique`, `QM.Lindblad.Structure.drift_difference`, `QM.Lindblad.Structure.energy_unique`

### open.continuity · Continuous channel semigroups and finite probes

A finite-dimensional continuous quantum Markov semigroup is exactly a Lindblad flow. Assuming the semigroup law for channels, it suffices to verify that each of d² particular pure states has return probability tending to one at time zero. The d⁴ initial transition rates determine the generator. One explicit spanning set uses basis states and the real and imaginary two-level superpositions for each unordered pair.

Nonempty finite basis, exact data and a fixed positive ℏ. The source supplies the semigroup conditions and the finite-dimensional theorem. The finite tests and identifiability argument extend that result. They require right limits and derivatives, with no estimate from a finite sample.

[Costa Rico, Gondolf and Möbus, archived TeX, source0.tex, lines 194–205](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/190307/source0.tex#L194-L205) · [arXiv 2512.04066v2](https://arxiv.org/abs/2512.04066v2)

`QM.Lindblad.Continuity.round_up`, `QM.Lindblad.Continuity.integer_multiple`, `QM.Lindblad.Continuity.exponential`, `QM.Lindblad.Continuity.local_doubling`, `QM.Lindblad.Continuity.small_times`, `QM.Lindblad.Continuity.density_span`, `QM.Lindblad.Continuity.evaluation_embedding`, `QM.Lindblad.Continuity.pure_limit_iff`, `QM.Lindblad.Model.state_continuous`, `QM.Lindblad.Model.isMarkov`, `QM.Lindblad.IsMarkov.family_zero`, `QM.Lindblad.IsMarkov.family_add`, `QM.Lindblad.IsMarkov.family_limit`, `QM.Lindblad.IsMarkov.exponential`, `QM.Lindblad.IsMarkov.lindblad`, `QM.Lindblad.semigroup_iff_lindblad`, `QM.Lindblad.return_probability`, `QM.Lindblad.return_self`, `QM.Lindblad.return_bound`, `QM.Lindblad.return_iff`, `QM.Lindblad.markov_iff_returns`, `QM.Lindblad.returns_iff_lindblad`, `QM.Lindblad.probes_exist`, `QM.Lindblad.Probes.embedding`, `QM.Lindblad.Probes.limit_iff`, `QM.Lindblad.Probes.pass_iff`, `QM.Lindblad.Probes.gksl`, `QM.Lindblad.Probes.response_injective`, `QM.Lindblad.Probes.transition_trace`, `QM.Lindblad.Probes.transition_injective`, `QM.Lindblad.Probes.initial_slope`, `QM.Lindblad.Probes.initial_rate`, `QM.Lindblad.Probes.initial_response_real`, `QM.Lindblad.Probes.determines_generator`, `QM.Lindblad.Probes.determines_channel`, `QM.Lindblad.Probes.same_channels`, `QM.Lindblad.Probes.determines_energy`, `QM.Lindblad.Polarization.pair_norm`, `QM.Lindblad.Polarization.pair_apply`, `QM.Lindblad.Polarization.pair_density`, `QM.Lindblad.Polarization.real_part`, `QM.Lindblad.Polarization.imag_part`, `QM.Lindblad.Polarization.prepare_diagonal`, `QM.Lindblad.Polarization.prepare_real`, `QM.Lindblad.Polarization.prepare_imag`, `QM.Lindblad.Polarization.prepare_mem`, `QM.Lindblad.Polarization.diagonal_mem`, `QM.Lindblad.Polarization.pair_mem`, `QM.Lindblad.Polarization.unit_mem`, `QM.Lindblad.Polarization.spans`, `QM.Lindblad.Polarization.probes_ket`

### open.fixed · Frigerio criterion for a faithful stationary density

The fixed algebra of observables is the joint commutant of the Hamiltonian, jumps and their adjoints. The density is unique exactly when the commutant consists of scalars. In this case the centered Poisson equation has a unique centered solution.

Finite-dimensional Lindblad semigroup with a positive definite stationary density. The source gives the commutant criterion. The polarization converse and the Poisson equation are additional conclusions in Lean.

[Hamazaki, Mochizuki, Oshima and Fuji, archived TeX, source0.tex, lines 2188–2227](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/191521/source0.tex#L2188-L2227) · [arXiv 2512.19922v2](https://arxiv.org/abs/2512.19922v2)

`QM.Lindblad.faithful_square`, `QM.Lindblad.faithful_sum`, `QM.Lindblad.Model.heisenberg_adjoint`, `QM.Lindblad.Model.dissipation`, `QM.Lindblad.Model.stationary_trace`, `QM.Lindblad.Model.heisenberg_of_commute`, `QM.Lindblad.Model.eigen_commutes`, `QM.Lindblad.Model.peripheral_iff`, `QM.Lindblad.Model.commutant_fixed`, `QM.Lindblad.Model.fixed_iff`, `QM.Lindblad.Model.frigerio`, `QM.Lindblad.Model.poisson_apply`, `QM.Lindblad.Model.poisson_mean`, `QM.Lindblad.Model.poisson_bijective`, `QM.Lindblad.Model.solve_poisson`, `QM.Lindblad.Model.kernel_scalar`, `QM.Lindblad.Model.unique_stationary`, `QM.Lindblad.Model.joint_drift`, `QM.Lindblad.Model.generator_left`, `QM.Lindblad.Model.generator_adjoint`, `QM.Lindblad.Model.commutant_stationary`, `QM.Lindblad.Model.positive_fixed`, `QM.Lindblad.Model.joint_affine`, `QM.Lindblad.Model.scalar_of_unique`, `QM.Lindblad.Model.unique_iff_scalar`, `QM.Lindblad.Model.unique_iff_fixed`, `QM.Lindblad.Model.unique_faithful_iff`

### open.relaxation · Convergence to a unique faithful steady state

Uniqueness of the faithful equilibrium implies convergence in operator norm of the evolution on matrices to the map X ↦ Tr(X)ρ. All finite measurement statistics converge to their equilibrium values, and universal convergence implies uniqueness.

Finite-dimensional, time-homogeneous Lindblad dynamics with a specified faithful stationary density ρ. The source states an irreducibility equivalence. The proof here uses uniform contraction of centered observables over a common time interval.

[Hamazaki, Mochizuki, Oshima and Fuji, archived TeX, source0.tex, lines 2052–2069](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/191521/source0.tex#L2052-L2069) · [arXiv 2512.19922v2](https://arxiv.org/abs/2512.19922v2)

`QM.Lindblad.Model.dissipation_zero`, `QM.Lindblad.Model.peripheral_square`, `QM.Lindblad.Model.peripheral_normal`, `QM.Lindblad.Model.imaginary_eigenvalue_zero`, `QM.Lindblad.Model.centered_peripheral_zero`, `QM.Lindblad.quadratic_continuous`, `QM.Lindblad.quadratic_nonneg`, `QM.Lindblad.quadratic_eq_zero`, `QM.Lindblad.quadratic_pos`, `QM.Lindblad.quadratic_scale`, `QM.Lindblad.Model.dissipationRate_nonneg`, `QM.Lindblad.Model.dissipationRate_zero`, `QM.Lindblad.Model.stationary_dissipation`, `QM.Lindblad.Model.quadratic_derivative`, `QM.Lindblad.Model.quadratic_antitone`, `QM.Lindblad.Model.observable_add_op`, `QM.Lindblad.Model.observable_smul`, `QM.Lindblad.Model.observable_zero_op`, `QM.Lindblad.Model.observable_mean`, `QM.Lindblad.Model.undamped_invariant`, `QM.Lindblad.Model.undamped_generator`, `QM.Lindblad.Model.undamped_eigenvalue`, `QM.Lindblad.Model.undamped_bot`, `QM.Lindblad.Model.constant_quadratic_zero`, `QM.Lindblad.centeredSphere_compact`, `QM.Lindblad.centeredSphere_ne`, `QM.Lindblad.centeredSphere_normalize`, `QM.Lindblad.quadratic_base`, `QM.Lindblad.Model.observable_continuous`, `QM.Lindblad.Model.strict_time`, `QM.Lindblad.Model.observable_real_scale`, `QM.Lindblad.Model.contraction_step`, `QM.Lindblad.Model.geometric_decay`, `QM.Lindblad.Model.centered_limit`, `QM.Lindblad.tracePairing_embedding`, `QM.Lindblad.replaceBy_apply`, `QM.Lindblad.Model.observable_limit`, `QM.Lindblad.Model.matrix_limit`, `QM.Lindblad.Model.superoperator_limit`, `QM.Lindblad.Model.relaxes`, `QM.Lindblad.Model.equilibrium_statistics`, `QM.Lindblad.Model.relaxation_iff_unique`

### open.monitoring · Rank-one monitoring of Lindblad evolution

Starting in the monitored ray P, the probability of passing n return tests separated by time t/n tends to exp(−Γt). The rate Γ is the sum of squared Hilbert–Schmidt norms of (1−P)LᵢP. The limiting probability is one at positive time exactly when each jump preserves the ray.

Nonnegative total time, a finite basis, a finite jump family and ideal projective measurements. The Markovian model is applied at arbitrarily short intervals. This is a deduction from the cited generator.

[Lidar, reformatted TeX, ToOQS_lectures.tex, lines 2651–2761](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L2651-L2761) · [arXiv 1902.00967](https://arxiv.org/abs/1902.00967)

`QM.Lindblad.hsSq_nonneg`, `QM.Lindblad.hsSq_eq_zero`, `QM.Lindblad.trace_compress`, `QM.Lindblad.outgoing_trace`, `QM.Lindblad.Model.escape_nonneg`, `QM.Lindblad.Model.escape_eq_zero`, `QM.Lindblad.Model.escape_trace`, `QM.Lindblad.Model.return_derivative`, `QM.Lindblad.Model.escape_rate`, `QM.Lindblad.project_ray`, `QM.Lindblad.Model.accept_cp`, `QM.Lindblad.Model.accept_apply`, `QM.Lindblad.Model.accept_pow`, `QM.Lindblad.Model.survival_eq`, `QM.Lindblad.Model.survival_mem`, `QM.Lindblad.Model.monitoring_limit`, `QM.Lindblad.Model.perfect_monitoring_iff`

## Planck

### planck.populations · Oscillator populations

The discrete Gibbs state on the Hermite basis exists exactly at positive inverse temperature. With r = exp(−βℏω), its level probabilities are (1−r)rⁿ. The unnormalized truncation at N levels has trace-norm error rᴺ. The trace distance to the pure ground state equals r. At infinite temperature the operator norm tends to zero and no trace-norm limit exists. The purity equals (1−r)/(1+r).

The canonical prescription uses the full quantum oscillator, with one state per energy. The historical index begins at 1, associated to n = 0 here. The trace-norm bounds refer to the modern density operator.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 7043–7058](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7043-L7058)

`QM.Planck.spacing_pos`, `QM.Planck.spacing_eq_gap`, `QM.Planck.level_eq`, `QM.Planck.level_pos`, `QM.Planck.ratio_pos`, `QM.Planck.boltzmann_eq`, `QM.Planck.ratio_lt_one`, `QM.Planck.ratio_norm_lt_one`, `QM.Planck.partition_hasSum`, `QM.Planck.summable_iff`, `QM.Planck.partition_eq`, `QM.Planck.partition_pos`, `QM.Planck.weight_pos`, `QM.Planck.weight_hasSum`, `QM.Planck.weight_eq`, `QM.Planck.weight_tail`, `QM.Planck.weight_cutoff`, `QM.Ensemble.canonical_condition`, `QM.Ensemble.canonical_val`, `QM.Ensemble.oscillator_law`, `QM.Ensemble.oscillator_level`, `QM.Ensemble.oscillator_mean`, `QM.Ensemble.oscillator_variance`, `QM.Ensemble.oscillator_truncation`, `QM.Ensemble.oscillator_distance`, `QM.Ensemble.oscillator_cold`, `QM.Ensemble.diagonal_coefficient`, `QM.Ensemble.diagonal_norm_le`, `QM.Ensemble.diagonal_norm`, `QM.Ensemble.oscillator_norm`, `QM.Ensemble.oscillator_trace_norm`, `QM.Ensemble.oscillator_purity`, `QM.Ensemble.oscillator_hot`, `QM.Ensemble.oscillator_no_hot_limit`

### planck.energy · Mean energy per oscillator

The mean is ℏω(1/2 + 1/(exp(ℏω/(kT))−1)). The derivative with respect to T is the energy variance divided by kT². The heat capacity tends to zero at zero temperature and to k at high temperature.

Positive mass, angular frequency, ℏ, k and temperature. The source gives the total for N oscillators. The conversion hν = ℏω, the direct fluctuation sum and both limits are verified separately. The total assumes additive energy.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 7107–7123](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7107-L7123)

`QM.Planck.occupation_hasSum`, `QM.Planck.occupation_eq`, `QM.Planck.occupation_pos`, `QM.Planck.occupation_exp`, `QM.Planck.meanEnergy_hasSum`, `QM.Planck.meanEnergy_occupation`, `QM.Planck.meanEnergy_eq`, `QM.Planck.above_ground`, `QM.Planck.ground_lt_meanEnergy`, `QM.Planck.energy_tail`, `QM.Planck.meanEnergy_cutoff`, `QM.Planck.occupation_second_moment`, `QM.Planck.occupation_variance`, `QM.Planck.variance_hasSum`, `QM.Planck.variance_eq`, `QM.Planck.variance_pos`, `QM.Planck.variance_ratio`, `QM.Planck.energy_second_moment`, `QM.Planck.ratio_deriv`, `QM.Planck.logPartition_eq`, `QM.Planck.logPartition_deriv`, `QM.Planck.meanEnergy_deriv`, `QM.Planck.spacing_eq_frequency`, `QM.Planck.exponent_eq`, `QM.Planck.planck`, `QM.Planck.planck_thermal`, `QM.Planck.planck_total`, `QM.Planck.energyAt_deriv`, `QM.Planck.heatCapacity_fluctuation`, `QM.Planck.heatCapacity_pos`, `QM.Planck.heatCapacity_eq`, `QM.Planck.energyAt_strictMono`, `QM.Planck.ratio_cold`, `QM.Planck.ground_weight_cold`, `QM.Planck.occupation_cold`, `QM.Planck.meanEnergy_cold`, `QM.Planck.zero_temperature`, `QM.Planck.exponent_cold`, `QM.Planck.heatCapacity_zero`, `QM.Planck.exponent_hot`, `QM.Planck.ratio_hot`, `QM.Planck.cutoff_hot`, `QM.Planck.planck_factor_limit`, `QM.Planck.equipartition`, `QM.Planck.energyAt_hot`, `QM.Planck.heatCapacity_hot`, `QM.Ensemble.oscillator_mean`, `QM.Ensemble.oscillator_variance`, `QM.Ensemble.oscillator_cold`

### planck.entropy · Entropy of the Boltzmann distribution

Summing −pₙ log pₙ gives the entropy divided by k. In terms of mean occupation m the result is (1+m) log(1+m) − m log m. Its thermodynamic derivative and the Helmholtz identity follow from the exact expressions.

Positive inverse temperature. The energy parametrization includes the zero-point term. The entropy series here uses the level probabilities of this diagonal state.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 7075–7104](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7075-L7104)

`QM.Planck.log_weight`, `QM.Planck.entropy_hasSum`, `QM.Planck.entropy_eq`, `QM.Planck.entropy_ratio`, `QM.Planck.entropy_pos`, `QM.Planck.entropy_occupation`, `QM.Planck.entropy_energy`, `QM.Planck.entropy_deriv`, `QM.Planck.entropyAt_deriv`, `QM.Planck.helmholtz_partition`, `QM.Planck.helmholtzAt_deriv`, `QM.Planck.entropy_cold`, `QM.Planck.entropy_zero_temperature`

### planck.thermal · Thermal part above the ground level

After subtracting the ground energy the mean becomes hν/(exp(hν/(kT))−1).

One oscillator at positive temperature, hν = ℏω. The frequency-density factor for radiation is separate.

[Planck, Eight Lectures on Theoretical Physics, 39017-t.tex, lines 4094–4107](https://github.com/GITenberg/Eight-Lectures-on-Theoretical-PhysicsDelivered-at-Columbia-University-in-1909_39017/blob/db635f2f6f3a839d04be8b66d0d033a9142fb300/39017-t/39017-t.tex#L4094-L4107)

`QM.Planck.above_ground`, `QM.Planck.planck_thermal`, `QM.Planck.spacing_eq_frequency`

### planck.radiation · Blackbody spectral energy density

The isotropic two-polarization energy density per unit ordinary frequency is 8πhν³/[c³(exp(hν/(kT))−1)]. The single-polarization radiance is c/(8π) times that density.

Positive h, c, k, T and ν. The thermal part excludes zero-point energy. The continuum counts plane waves in the Euclidean frequency ball with two polarizations per unit volume. The proof uses its volume derivative without a discrete cavity limit.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 8106–8117](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8106-L8117)

`QM.Planck.modeCount_eq`, `QM.Planck.modeCount_deriv`, `QM.Planck.mode_spacing`, `QM.Planck.modeEnergy_eq`, `QM.Planck.modeEnergy_of_spacing`, `QM.Planck.planck_radiation`, `QM.Planck.radiationDensity_pos`, `QM.Planck.planck_radiance`, `QM.Planck.radiationDensity_kernel`

### planck.limits · Rayleigh–Jeans and Wien frequency limits

The Planck density approaches the Rayleigh–Jeans approximation in relative terms at low frequency and the Wien approximation at high frequency. Extending the Rayleigh–Jeans law to all frequencies yields cubic growth in the cutoff and a divergent total energy.

Fixed positive h, c, k and absolute temperature. All limits and comparisons concern density per unit frequency.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 8199–8240](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8199-L8240)

`QM.Planck.rayleighJeans_modes`, `QM.Planck.rayleighJeans_ratio`, `QM.Planck.radiationDensity_lt_classical`, `QM.Planck.rayleighJeans_limit`, `QM.Planck.rayleighJeans_cutoff`, `QM.Planck.ultraviolet_divergence`, `QM.Planck.rayleighJeans_not_integrable`, `QM.Planck.wien_ratio`, `QM.Planck.wien_limit`

### planck.stefan · Thermal integral and Stefan–Boltzmann law

The integral of x³/(exp(ax)−1) over positive x is π⁴/(15a⁴). The integrated energy density of the radiation field scales as T⁴. Integrating its projected radiance over the outward hemisphere gives σT⁴, with σ = π²k⁴/(60c²ℏ³).

a > 0 and positive physical constants. The projected hemisphere calculation assumes isotropic radiation. The termwise integral is justified by absolute summability, with the zeta value supplied by Mathlib.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 8255–8284](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8255-L8284)

`QM.Planck.planck_series`, `QM.Planck.integral_radiationTerm`, `QM.Planck.integrable_radiationTerm`, `QM.Planck.radiationTerm_integrals`, `QM.Planck.planck_integral`, `QM.Planck.planck_integrable`, `QM.Planck.radiationConstant_pos`, `QM.Planck.stefanConstant_pos`, `QM.Planck.stefan_boltzmann_density`, `QM.Planck.radiationDensity_integrable`, `QM.Planck.hemisphereFlux_eq`, `QM.Planck.stefan_boltzmann`, `QM.Planck.stefanConstant_hbar`

### planck.wavelength · Change of spectral coordinate

The density per unit wavelength is c/λ² times the frequency density at c/λ. Integrals agree on every measurable positive band and its frequency image.

Positive speed and temperature. The absolute Jacobian accounts for orientation reversal.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 8125–8141](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8125-L8141)

`QM.Planck.frequency_deriv`, `QM.Planck.wavelengthDensity_eq`, `QM.Planck.planck_wavelength`, `QM.Planck.planck_wavelength_radiance`, `QM.Planck.wavelength_band`, `QM.Planck.wavelengthDensity_integrable`, `QM.Planck.wavelength_total`

### planck.wien · Two distinct Wien displacement laws

The dimensionless frequency maximum is strictly between 2.82143 and 2.82144, while the wavelength maximum is strictly between 4.96511 and 4.96512. Both peaks are unique and νₘₐₓ < c/λₘₐₓ.

Positive h, c, k, T. The historical source treats the wavelength maximum. Lean derives both from the unique positive root of n(1−exp(−x))=x for n=3 and n=5. The enclosures use rational Taylor sums and explicit remainders.

[Planck, The Theory of Heat Radiation, 40030-t.tex, lines 8286–8312](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8286-L8312)

`QM.Planck.peakSlope_deriv`, `QM.Planck.peakSlope_pos_left`, `QM.Planck.peakSlope_decreasing`, `QM.Planck.peak_exists`, `QM.Planck.wienRoot_bounds`, `QM.Planck.wienRoot_pos`, `QM.Planck.wienRoot_spec`, `QM.Planck.wienRoot_equation`, `QM.Planck.peakSlope_pos`, `QM.Planck.peakSlope_neg`, `QM.Planck.wienRoot_unique`, `QM.Planck.spectralShape_deriv`, `QM.Planck.spectralShape_increasing`, `QM.Planck.spectralShape_decreasing`, `QM.Planck.spectralShape_peak`, `QM.Planck.frequencyPeak_pos`, `QM.Planck.wavelengthPeak_pos`, `QM.Planck.frequency_displacement`, `QM.Planck.wavelength_displacement`, `QM.Planck.frequency_shape`, `QM.Planck.wavelength_shape`, `QM.Planck.frequency_argument`, `QM.Planck.wavelength_argument`, `QM.Planck.frequency_peak`, `QM.Planck.wavelength_peak`, `QM.Planck.peak_product`, `QM.Planck.peaks_distinct`, `QM.Planck.frequency_root_bounds`, `QM.Planck.wavelength_root_bounds`
