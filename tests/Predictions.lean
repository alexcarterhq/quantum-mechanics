import QM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Exact regression examples. The observables, outcomes, signs and numerical
factors in these statements are fixed independently of the implementation.
-/

noncomputable section

open QM Spin Experiment MeasureTheory
open scoped NNReal

-- A positive value of ħ may be chosen freely for this spin experiment.
variable (h : Hbar)

example (ω : ℝ) :
    click h ω 0 isStarProjection_zMinus = 0 ∧ click h ω 0 isStarProjection_yPlus = 1 / 2 := by
  simpa only [click_eq, psi_zero] using (show prob zMinus initial = 0 ∧
    prob yPlus initial = 1 / 2 from initial_outcomes)

-- The convention for the sign of the imaginary component matters here.
example :
    click h 1 (Real.pi / 2) isStarProjection_zMinus = 1 / 2 ∧
    click h (-1) (Real.pi / 2) isStarProjection_zMinus = 1 / 2 ∧
    click h 1 (Real.pi / 2) isStarProjection_yPlus = 0 ∧
    click h (-1) (Real.pi / 2) isStarProjection_yPlus = 1 :=
  direction_test h 1 (Real.pi / 2) (one_mul _)

-- A successful Z− outcome is conditioned on a nonzero probability.
example :
    Projective.weight yPlus (zMinus (ket h 1 (Real.pi / 2))) = 1 / 4 ∧
    ∃ p : 0 < Projective.weight zMinus (ket h 1 (Real.pi / 2)),
      Projective.weight yPlus (Projective.select zMinus (ket h 1 (Real.pi / 2)) p) = 1 / 2 :=
  ordered_test h 1 (Real.pi / 2) (one_mul _)

example :
    click h 1 (Real.pi / 2) isStarProjection_yPlus = 0 ∧
    Projective.weight yPlus (zMinus (ket h 1 (Real.pi / 2))) +
      Projective.weight yPlus ((1 - zMinus) (ket h 1 (Real.pi / 2))) = 1 / 2 :=
  ⟨(direction_test h 1 (Real.pi / 2) (one_mul _)).2.2.1, y_after_unread_z _ (ket_unit h _ _)⟩

example : click h 1 Real.pi isStarProjection_zMinus = 1 ∧
    click h 1 Real.pi isStarProjection_yPlus = 1 / 2 := by
  rw [click_eq, click_eq]
  exact half_turn _ _ (one_mul _)

example : ket h 1 (2 * Real.pi) = -initial ∧ ket h 1 (4 * Real.pi) = initial := by
  rw [ket_eq, ket_eq]
  exact ⟨psi_full_turn _ _ (one_mul _), psi_two_turns _ _ (one_mul _)⟩

example : ¬ Commute zMinus yPlus := incompatible

-- Check the score computed directly from the four joint distributions.
example : Bell.chsh (fun i j => Bell.productAverage (Bell.joint (Bell.alice i) (Bell.bob j))) =
    2 * Real.sqrt 2 ∧ 2 < Bell.chsh Bell.experiment :=
  ⟨Bell.chsh_from_joint, Bell.chsh_violation⟩

example : qConditionalEnt Composite.pair = -Real.log 2 := Composite.pair_entropy.2.2.2

example (G : CPTPMap (Fin 2) (Fin 3)) :
    (((CPTPMap.id (dIn := Fin 2)).prod G) Composite.pair).traceRight = Composite.pair.traceRight :=
  Composite.no_signal_to_left G Composite.pair

example (ψ : (Fin 2 → Fin 4) → ℂ) (ha : Identical.Fermionic ψ) (i : Fin 4) :
    ψ (fun _ => i) = 0 := Identical.exclusion ha _ (i := 0) (j := 1) (by decide) rfl

example (P : Wave.FreeParticle) (t K : ℝ) (hk : 0 < K) :
    (P.measureMomentum (P.propagator t (Wave.packet K))).real (Set.Icc 0 (Real.pi * P.hbar * K)) =
      1 / 2 := P.packet_lower_half hk t

example (Q : Wave.Well) : Q.energy 1 = 4 * Q.energy 0 := by
  rw [Q.energy_formula, Q.energy_formula]
  push_cast
  ring

example (Q : Wave.Oscillator) : Q.energy 1 - Q.energy 0 = Q.hbar * Q.omega :=
  Q.energy_gap 0

example (H : QuantumMechanics.HydrogenAtom 3) :
    H.energyLevel 1 - H.energyLevel 0 = 3 * H.m * H.k ^ 2 / (8 * (Constants.ℏ : ℝ) ^ 2) :=
  Coulomb.first_gap H

example (H : QuantumMechanics.HydrogenAtom 3) (hk : 0 < H.k) :
    ∃ v : QuantumMechanics.SpaceDHilbertSpace 3, ‖v‖ = 1 ∧
      ∀ t : ℝ, ∃ hn : ‖Coulomb.propagator H t v‖ = 1,
        (Spectral.energyLaw (Coulomb.hamiltonian H) (Coulomb.closure_self_adjoint H)
          (Coulomb.propagator H t v) hn : Measure ℝ) = Measure.dirac (-H.rydbergEnergy) := by
  simpa using Coulomb.sharp_spectrum_line H hk 0

example (H : QuantumMechanics.HydrogenAtom 3) (hk : 0 < H.k) :
    IsLeast {E : ℝ | (E : ℂ) ∈ (Coulomb.hamiltonian H).spectrum}
      (-(H.m * H.k ^ 2 / (2 * (Constants.ℏ : ℝ) ^ 2))) :=
  Coulomb.ground_spectrum H hk

example (P : Scattering.Problem) :
    ‖P.reflectedAmplitude‖ ^ 2 + ‖P.transmittedAmplitude‖ ^ 2 = 1 := P.unit_flux

example (γ t : ℝ≥0) (ρ : MState (Fin 2)) :
    (Dephasing.channel γ t ρ).m 0 0 = ρ.m 0 0 := Dephasing.populations γ t ρ 0

example (ω t : ℝ) (x : Spin.Space) :
    Symmetry.spinReversal.map (Bounded.evolve h (Spin.hamiltonian h.val ω) t x) =
      Bounded.evolve h (Spin.hamiltonian h.val (-ω)) (-t) (Symmetry.spinReversal.map x) :=
  Symmetry.spin_evolution h ω t x

-- Keeping only the unbroken sequence and marginalizing over earlier outcomes differ.
example :
    Spin.monitored h 1 Real.pi 2 = 1 / 4 ∧ Spin.finalDown 1 Real.pi 2 = 1 / 2 :=
  Spin.two_pulses h 1 Real.pi (one_mul _)

example (ω : ℝ) : Bounded.energySpread (Spin.hamiltonian h.val ω) initial =
    h.val * |ω| / 2 := Spin.transverse_spread h ω

example :
    Bell.alternate Bell.experiment = 0 ∧
    Bell.chsh Bell.experiment ^ 2 + Bell.alternate Bell.experiment ^ 2 = 8 :=
  Bell.experiment_boundary

example (p : Tomography.Triple) :
    (∃! ρ, Tomography.IsDensity ρ ∧ Tomography.frequencies ρ = p) ↔
      Tomography.radiusSq (Tomography.centered p) ≤ 1 := Tomography.mixed_data_iff p

-- The oscillator state has a phase change even after the spatial density revives.
example (Q : Wave.Oscillator) (ψ : Wave.Hilbert) :
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      Q.period ψ = -ψ ∧
    Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale
      (2 * Q.period) ψ = ψ := ⟨Q.revival ψ, Q.two_periods ψ⟩

example (Q : Wave.Oscillator) (ψ : Wave.Hilbert) :
    Wave.born (Q.evolution (Q.period / 4) ψ) =
      (Q.measureMomentum ψ).map (fun p => p / (Q.mass * Q.omega)) ∧
    Q.measureMomentum (Q.evolution (Q.period / 4) ψ) =
      (Wave.born ψ).map (fun x => -(Q.mass * Q.omega) * x) :=
  ⟨Q.quarter_position ψ, Q.quarter_momentum ψ⟩

example (Q : Wave.Well) (ψ : Q.State) (hψ : ‖ψ‖ = 1)
    (hl : ∀ᵐ x ∂Q.measure, Q.length / 2 ≤ x → ψ x = 0) :
    (Wave.coordinateMeasure (Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op
      Q.actionScale (Q.revivalTime / 4) ψ)).real (Set.Iio (Q.length / 2)) = 1 / 2 :=
  Q.quarter_left_half ψ hψ hl

example (P : Scattering.Problem) (ht : P.E = P.Q.V₀) :
    P.transmission = (1 + P.Q.m * P.Q.V₀ * P.width ^ 2 / (2 * P.hbar ^ 2))⁻¹ :=
  P.transmission_threshold ht

open AngularMomentum.TwoHalves in
example :
    ‖singletTest (coordinates (product 0 1))‖ ^ 2 = 1 / 2 ∧
    ‖tripletTest (coordinates (product 0 1))‖ ^ 2 = 1 / 2 :=
  antiparallel.2.2

open Adiabatic in
example {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi) {ψ : ℝ → Spin.Space}
    (hψ : Horizontal (ground Ω) ψ) (hn : ‖ψ 0‖ = 1) :
    sumPort (ψ 0) (ψ t) = 0 ∧ differencePort (ψ 0) (ψ t) = 1 :=
  parallel_interference ht hψ hn

-- Two fermions on four sites have six allowed configurations.
example : Module.finrank ℂ (Fermion.sectorSpace (2 : Fermion.Count (Fin 4))) = 6 := by
  rw [Fermion.sector_dimension]
  decide

-- A spectator in the middle site does not change the probability of a transfer.
example :
    Projective.weight (Fermion.occupation (2 : Fin 3))
      (Fermion.evolve h 1 0 2 (Real.pi / 2) (Fermion.ket {0,1})) = 1 := by
  rw [Fermion.arrival_probability h 1 _ (by decide) (by decide) (by decide),
    one_mul, Real.sin_pi_div_two, one_pow]

-- Check the factor of two in the Clifford convention.
example (b : Bool) :
    Fermion.majorana (0 : Fin 1) b * Fermion.majorana 0 b = 1 ∧
    Fermion.majorana (0 : Fin 1) b * Fermion.majorana 0 b ≠ (2 : ℂ) • (1 : Fermion.Op (Fin 1)) :=
  ⟨Fermion.majorana_square _ _, Fermion.majorana_not_double _ _⟩

open ProductFormula in
example :
    ‖bracket pauliX pauliZ‖ = 2 ∧
    ‖bracket pauliX (bracket pauliX pauliZ)‖ = 4 ∧
    ‖bracket pauliZ (bracket pauliZ pauliX)‖ = 4 := spin_brackets

-- With ℏ = 1 and t = 1, ten symmetric steps have operator error ≤ 1/200.
open ProductFormula in
example (hs : h.val = 1) :
    ‖strangStep h pauliX pauliZ (1/10) ^ 10 - Bounded.evolve h (pauliX+pauliZ) 1‖ ≤
      1 / 200 := by
  have he := (spin_pulses h 1 (n := 10) (by decide)).2
  norm_num [hs] at he
  exact he

-- At t = 0 repeated measurements of Z− give the original Z− population.
open ProductFormula ProbabilisticTheory QuantumMechanics in
example (ρ : DensityOperator Spin.Space) :
    success ρ.toState (compress h pauliX zMinus 0 ^ 4) =
      Measurement.born ρ.toState (Effect.ofProjection isStarProjection_zMinus) := by
  have he := zeno_loss ρ.toState h pauliX zMinus isSelfAdjoint_pauliX isStarProjection_zMinus
    0 (n := 4) (by decide)
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Set.mem_Icc] at he
  exact (sub_eq_zero.mp (le_antisymm he.2 he.1)).symm

example (Q : Wave.Oscillator) (ψ : Wave.Hilbert) :
    Integrable id (Q.system.resolution.diagonalMeasure ψ) ↔
      ψ ∈ Wave.position.domain ∧ ψ ∈ Q.momentumOperator.domain := Q.integrable_energy_iff ψ

example (Q : Wave.Oscillator) (ψ : Wave.Hilbert) :
    ∀ᵐ x ∂volume, Q.evolution (Q.period / 4) ψ x =
      (Complex.exp (-(Real.pi : ℂ) / 4 * Complex.I) *
        Real.sqrt (Q.mass * Q.omega / (2 * Real.pi * Q.hbar))) *
      Wave.fourier ψ (Q.mass * Q.omega / (2 * Real.pi * Q.hbar) * x) :=
  Q.quarter_fourier ψ

section Hydrogen
open QuantumMechanics Coulomb
variable (A : HydrogenAtom 3) (ha : 0 < A.k)
include ha

-- The spinless ground level is simple and the first two excited levels have 4 and 9 states.
example : Module.finrank ℂ (eigenspace A (-A.rydbergEnergy)) = 1 ∧
    Module.finrank ℂ (eigenspace A (A.energyLevel 1)) = 4 ∧
    Module.finrank ℂ (eigenspace A (A.energyLevel 2)) = 9 := by
  exact ⟨ground_simple A ha, multiplicity A ha 1, multiplicity A ha 2⟩

-- Half a Rydberg below threshold is strictly between the first two levels.
example : ((-A.rydbergEnergy / 2 : ℝ) : ℂ) ∉ (hamiltonian A).spectrum := by
  have hp := A.rydbergEnergy_pos ha.ne'
  apply gap A ha 0
  · rw [energy_zero_level]
    linarith
  · rw [energy_formula]
    norm_num
    linarith

example : ((-A.rydbergEnergy / 9 : ℝ) : ℂ) ∈ (hamiltonian A).pointSpectrum := by
  rw [point_iff A ha]
  exact ⟨2, by rw [energy_formula]; norm_num⟩

example : (0 : ℂ) ∈ (hamiltonian A).continuousSpectrum := by
  simpa using nonnegative_continuous A ha (le_refl (0 : ℝ))

end Hydrogen

-- A freely moving packet with unit initial variance broadens ballistically.
example (P : Wave.FreeParticle) (a p t : ℝ) :
    Wave.distributionVariance (Wave.born
      (P.propagator t (P.movingGaussian (show 0 < (1:ℝ) by norm_num) a p))) =
      ENNReal.ofReal (1 + (t * P.hbar / (2 * P.mass)) ^ 2) := by
  simpa using P.movingGaussian_position_variance (show 0 < (1:ℝ) by norm_num) a p t

example (P : Wave.FreeParticle) (a p t : ℝ) :
    (∫ q, q ∂P.measureMomentum
      (P.propagator t (P.movingGaussian (show 0 < (1:ℝ) by norm_num) a p))) = p :=
  P.movingGaussian_momentum_mean _ a p t

-- Cyclic driving of a two-level system at inverse temperature 1.
open Thermal in
example (A : HermitianMat (Fin 2) ℂ) (U : Drive (Fin 2)) :
    ∑ i, ∑ j, joint A A U 1 i j * Real.exp (-work A A i j) = 1 := by
  simpa using jarzynski_cycle A U 1

-- At the ionization threshold every open window can be certain while the
-- probability of measuring exactly the threshold is zero for the same state.
open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) (δ : ℝ) (hd : 0 < δ) :
    ∃ x : SpaceDHilbertSpace 3, ‖x‖ = 1 ∧
      energyMeasure A x (Metric.ball 0 δ) = 1 ∧ energyMeasure A x {0} = 0 := by
  obtain ⟨x,hn,hs,hz,_⟩ := continuum_window A ha (le_refl (0 : ℝ)) hd
  exact ⟨x,hn,hs,hz⟩

open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) :
    Module.finrank ℂ (levelFilter A 2).toLinearMap.range = 9 := level_rank A ha 2

-- The enhancement factor for adding a boson is the occupation plus one.
open Boson in
example : ‖(cre (0 : Fin 2) (e (fun _ => 1000)) : Boson.Space (Fin 2))‖ ^ 2 = 1001 := by
  rw [cre_e_norm_sq]
  norm_num

open Boson in
example (x : (commutator (annihilation (0 : Fin 2)) (creation 1)).domain) :
    commutator (annihilation (0 : Fin 2)) (creation 1) x = 0 := by
  rw [ccr_closed]
  norm_num

-- The scattering operator preserves the below-threshold energy sector.
open WaveOperators QuantumMechanics in
example (P : Particle) (V : Potential) (x : SpaceDHilbertSpace 3) :
    P.S V (Spectral.event (P.free 3) (P.free_selfAdjoint 3) (Set.Iio 1) x) =
      Spectral.event (P.free 3) (P.free_selfAdjoint 3) (Set.Iio 1) (P.S V x) :=
  P.S_energy V x measurableSet_Iio

-- For principal quantum numbers 1, 2, 3 the whole vectors return after
-- lcm(1, 4, 9) = 36 ground periods, including their global phase.
open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) : returnTime A 3 = bohrPeriod A * 36 := by
  have h : periodSteps 3 = 36 := by decide
  rw [returnTime,h]
  norm_num

open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) (x : SpaceDHilbertSpace 3) :
    propagator A (bohrPeriod A * 4) (partialBound A 2 x) = partialBound A 2 x := by
  have h : periodSteps 2 = 4 := by decide
  simpa [returnTime,h] using partialBound_return A ha 2 x

-- No half-particle eigenvalue, even with arbitrary superpositions.
open Boson in
example : ¬ ∃ x : (number (Fin 3)).domain, x.val ≠ 0 ∧
    number (Fin 3) x = (1 / 2 : ℂ) • x.val := by
  rw [number_eigenvalue_iff]
  rintro ⟨k,hk⟩
  have h : (k : ℝ) * 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact (eq_div_iff two_ne_zero).mp hk
  have he : k * 2 = 1 := by exact_mod_cast h
  omega

open Boson in
example : dGamma (1 : Matrix (Fin 2) (Fin 2) ℂ) = number (Fin 2) := dGamma_identity

-- A scattering state never gives any prescribed exact energy.
open WaveOperators QuantumMechanics in
example (P : Particle) (V : Potential) (d : Direction) (x : SpaceDHilbertSpace 3)
    (hx : x ∈ (P.wave V d).range) (E : ℝ) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure x {E} = 0 :=
  P.range_absolutelyContinuous V d hx (measure_singleton E)

-- Count orbitals through the third principal level, and locate the 14th
-- variational energy despite the ninefold degeneracy of the last shell.
open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) :
    Module.finrank ℂ (lowerSpace A 3) = 14 := by
  rw [lowerSpace_count A ha]

open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) :
    IsLeast (Spectral.trialBounds (hamiltonian A) 14) (-A.rydbergEnergy / 9) := by
  have he := minmax A ha 2 14 (by decide) (by decide)
  rw [energy_formula] at he
  norm_num at he
  exact he

-- An energy excess of at most 3/400 Ry gives at least 99% ground weight.
open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) (u : (hamiltonian A).domain)
    (hu : ‖u.val‖ = 1) (hm : Coulomb.mean A u + A.rydbergEnergy ≤ 3*A.rydbergEnergy/400) :
    99 / 100 ≤ ‖levelFilter A 0 u‖ ^ 2 := by
  have h := (ground_error A u ha hu).trans hm
  have hp := A.rydbergEnergy_pos ha.ne'
  apply le_of_mul_le_mul_left _ hp
  linarith

-- One indistinguishable boson in each input gives zero coincidences at balance.
open Boson Boson.BeamSplitter in
example : evolve h 1 (Real.pi / 4) (ket oneEach) oneEach = 0 :=
  (hong_ou_mandel h (one_mul _)).1

open Boson Boson.BeamSplitter in
example : ‖evolve h 1 (Real.pi / 4) (ket oneEach) bothLeft‖ ^ 2 = 1 / 2 :=
  (hong_ou_mandel h (one_mul _)).2.1

-- Multimode coherent light has vacuum probability exp(−total intensity).
open Boson in
example (α : Fin 3 → ℂ) :
    Projective.weight (numberEvent (Fin 3) {0}) (coherent α) =
      Real.exp (-totalIntensity α) := by
  simpa using coherent_total_poisson α 0

-- In the orthogonality formulation the first excited shell still ends at k=5.
open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) :
    IsGreatest (Spectral.complementaryBounds (hamiltonian A) 5)
      (-A.rydbergEnergy / 4) := by
  have he := Coulomb.maxmin A ha 1 5 (by decide) (by decide)
  rw [energy_formula] at he
  norm_num at he
  exact he

-- A coherent input of equal complex amplitude in each port leaves a dark port.
open Boson Boson.BeamSplitter in
example (z : ℂ) :
    Projective.weight (modeEvent 1 0)
      (evolve h 1 (Real.pi / 4) (coherent ![z,z])) = 1 :=
  (bright_dark h (one_mul _) z 0).1

-- The bright port has mean intensity 2 when each input amplitude is one.
open Boson Boson.BeamSplitter in
example :
    Projective.weight (modeEvent 0 0)
      (evolve h 1 (Real.pi / 4) (coherent ![(1 : ℂ),1])) = Real.exp (-2) := by
  simpa using (bright_dark h (one_mul _) (1 : ℂ) 0).2

-- A normalized recurrent wave packet whose fifth return has squared error
-- at most 1/8 and whose ray never returns exactly.
open Coulomb QuantumMechanics in
example (A : HydrogenAtom 3) (ha : 0 < A.k) :
    ∃ x : (hamiltonian A).domain, ‖x.val‖ = 1 ∧
      ‖propagator A (returnTime A 5) x.val - x.val‖ ^ 2 ≤ 1 / 8 ∧
      ∀ t : ℝ, t ≠ 0 → ∀ z : ℂ, propagator A t x.val ≠ z • x.val := by
  obtain ⟨x,hn,_,_,_,he,_,hp⟩ :=
    recurrent_aperiodic A ha (q := 1/2) (by norm_num) (by norm_num)
  exact ⟨x,hn,(he 5).trans (by norm_num),hp⟩

-- A passive two-port input with one quantum in each mode has zero amplitude
-- to emerge with a quantum in each of three output modes.
open scoped Matrix in
open Boson in
example (A : Matrix (Fin 3) (Fin 2) ℂ) (ha : Aᴴ * A = 1) :
    gamma ha (ket (fun _ => 1)) (fun _ => 1) = 0 := by
  apply gamma_selection
  simp [grade]

-- Below the explicit smallness threshold the full interacting system has
-- no negative energy outcomes and the outgoing velocity law has unit mass.
open WaveOperators QuantumMechanics in
example (P : Particle) (V : Potential) (hs : P.Small V) (x : SpaceDHilbertSpace 3) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure x
      (Set.Iio 0) = 0 :=
  P.small_energy_nonnegative V hs x

open WaveOperators QuantumMechanics in
example (P : Particle) (V : Potential) (hs : P.Small V) (x : SpaceDHilbertSpace 3)
    (hx : ‖x‖ = 1) :
    P.velocityLaw (P.S V x) Set.univ = 1 :=
  (P.small_S_probability V hs hx).measure_univ

-- The two-particle coincidence probability agrees in symmetric coordinates
-- and occupation coordinates, including both orders of the detected modes.
open Boson in
example (x : Boson.Space (Fin 2)) (hx : x ∈ sector (Fin 2) 2) :
    ∑ p : Fin 2 → Fin 2 with occupancy p = (fun _ => 1),
      ‖coordinates (Fin 2) 2 x p‖ ^ 2 = ‖x (fun _ => 1)‖ ^ 2 :=
  ordered_grouped hx _

-- Attractive finite-range wells can have a purely continuous spectrum.
open WaveOperators QuantumMechanics in
example (P : Particle) :
    (P.total (P.ballWell 0 1 1)).continuousSpectrum = Complex.ofReal '' Set.Ici (0 : ℝ) :=
  P.ballWell_continuousSpectrum 0 1 (by norm_num)

-- At positive unit energy the weighted Coulomb response has a width-independent bound.
open Coulomb.AC QuantumMechanics in
example (A : HydrogenAtom 3) (x : X) (hx : ‖x‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∫ r in Set.Ioc (1:ℝ) (9/8), density A ⟨1,δ,by norm_num,hd⟩ x r ≤ 3/2 := by
  simpa [hx] using density_integral A ⟨1,δ,by norm_num,hd⟩ x

-- A Lebesgue-null set of energies at or above ionization has zero
-- probability, including uncountable null sets.
open QuantumMechanics Coulomb in
example (A : HydrogenAtom 3) (ha : 0 < A.k) (x : SpaceDHilbertSpace 3)
    {B : Set ℝ} (hb : B ⊆ Set.Ici 0) (hz : volume B = 0) :
    energyMeasure A x B = 0 := by
  rw [← Measure.restrict_eq_self _ hb]
  exact continuum_absolute_continuity A ha x hz

-- Only identical sites contribute an on-site pair energy.
open BoseHubbard in
example (u : ℝ) :
    interaction (fun _ : Fin 2 => u) ![2, 0] -
      interaction (fun _ : Fin 2 => u) ![1, 1] = u := by
  norm_num [interaction, Fin.sum_univ_two]

-- A weak spherical step sends positive weight to a detector with zero
-- incoming probability. The early detector is reflected in space.
open scoped Topology in
open Filter QuantumMechanics WaveOperators in
example (P : Particle) (p y : Space 3) (r c : ℝ) (hc : c ≠ 0)
    (hs : |c| < P.ballThreshold p y r 1) :
    let V := Particle.ballStep p r c
    ∃ (u : SpaceDHilbertSpace 3) (E : Set (Space 3)) (b : ℝ),
      ‖u‖ = 1 ∧ IsSector (y - p) E ∧ 0 < b ∧
      Tendsto (fun t => (density ((P.interacting V).U (-t) u)).real ((fun q => -q) ⁻¹' E))
        atTop (𝓝 0) ∧
      Tendsto (fun t => (density ((P.interacting V).U t u)).real E) atTop (𝓝 b) :=
  P.ball_sector_experiment zero_lt_one hc hs

-- With J=√3 and U=4 the two-boson dimer makes a number-entangled
-- superposition at πℏ/4 and transfers both particles at πℏ/2.
open Boson Boson.BeamSplitter BoseHubbard.Dimer in
example :
    let v := flow h (Real.sqrt 3) 4 (Real.pi * h.val / 4) (ket bothLeft)
    Projective.weight (modeEvent 0 1) v = 0 ∧
    Projective.weight (modeEvent 0 2) v = 1 / 2 ∧
    Projective.weight (modeEvent 0 0) v = 1 / 2 := by
  simpa [τ] using pair_superposition_statistics h (ε := 1) zero_lt_one

open Boson Boson.BeamSplitter BoseHubbard.Dimer in
example :
    flow h (Real.sqrt 3) 4 (Real.pi * h.val / 2) (ket bothLeft) = -ket bothRight := by
  have ht : Real.pi * h.val / 2 = 2 * τ h 1 := by unfold τ; ring
  rw [ht]
  simpa using pair_transfer h (ε := 1) zero_lt_one

-- Repulsion rules out all stationary normalizable states, including at threshold.
open QuantumMechanics Coulomb in
example (A : HydrogenAtom 3) (ha : A.k < 0) :
    (hamiltonian A).pointSpectrum = ∅ ∧
    (hamiltonian A).spectrum = Complex.ofReal '' Set.Ici (0:ℝ) :=
  ⟨repulsive_no_eigenvalues A ha.le, repulsive_spectrum A ha.le⟩

-- A continuum-selected hydrogen packet loses its survival amplitude in both
-- time directions, regardless of the sign of the coupling.
open scoped Topology InnerProductSpace in
open QuantumMechanics Coulomb Filter in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3) :
    let y := continuumFilter A x
    Tendsto (fun t => ⟪y,propagator A t y⟫_ℂ) (cocompact ℝ) (𝓝 0) :=
  Spectral.autocorrelation_decay Constants.ℏ _ (closure_self_adjoint A) _
    (continuum_filter_ac A x)

-- The lower limit of the squared return error is twice the continuum
-- probability for a normalized state. A quarter yields one half.
open QuantumMechanics Coulomb Filter in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3)
    (hc : ‖continuumFilter A x‖ ^ 2 = 1 / 4) :
    liminf (fun t => ‖propagator A t x - x‖ ^ 2) atTop = 1 / 2 := by
  rw [return_liminf, hc]
  norm_num

-- At μ = U with zero hopping there are independent choices between
-- one and two bosons at each of four sites.
open BoseHubbard.Atomic in
example : Module.finrank ℂ (eigenspace (Fin 4) 1 1 (base (Fin 4) 1 1 1)) = 16 := by
  have hb := boundary_rank (Fin 4) (u := 1) zero_lt_one 1
  rw [Nat.cast_one, mul_one, Fintype.card_fin] at hb
  exact hb

-- The forward second-order coefficient of S has nonpositive real part
-- even if scattering completeness has not been established.
open WaveOperators QuantumMechanics in
example (L : Localizer) (P : Particle) (x : SpaceDHilbertSpace 3) (hx : L.Probe P x) :
    (L.weakSecondBorn P x x).re ≤ 0 := by
  linarith only [L.weak_optical_forward P hx, sq_nonneg ‖L.firstScattered P x‖]

-- Every bounded ball eventually records vanishing probability in the
-- repulsive Coulomb problem, at either end of the time axis.
open scoped Topology in
open QuantumMechanics Coulomb WaveOperators Filter in
example (A : HydrogenAtom 3) (ha : A.k < 0) (x : SpaceDHilbertSpace 3)
    (R : ℝ) (q : Space 3) :
    Tendsto (fun t => (density (propagator A t x)).real (Metric.ball q R))
      (cocompact ℝ) (𝓝 0) :=
  repulsive_escape A x measurableSet_ball Metric.isBounded_ball ha.le

-- If 75 percent of the probability is in bound levels, the eventual
-- large-radius escape probability is one quarter.
open scoped Topology in
open QuantumMechanics Coulomb WaveOperators Filter in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3) (hn : ‖x‖ = 1)
    (hb : ‖boundFilter A x‖ ^ 2 = 3 / 4) :
    Tendsto (fun p : ℝ × ℝ =>
      (density (propagator A p.2 x)).real (Metric.ball 0 p.1)ᶜ)
      (atTop.curry (cocompact ℝ)) (𝓝 (1 / 4)) := by
  have hw := filter_weights A x
  rw [hn, one_pow, hb] at hw
  have hc : ‖continuumFilter A x‖ ^ 2 = 1 / 4 := by linarith only [hw]
  rw [← hc]
  exact ionization_probability A x

-- The single-fermion sector sees no on-site repulsion at any coupling.
open Hubbard in
example (G : Bonds (Fin 3)) (t : Couplings (Fin 3)) (U : ℝ) :
    hamiltonian G t U (Fermion.ket {up 0}) = kinetic G t (Fermion.ket {up 0}) :=
  one_particle G t U (up 0)

-- The missing squared norm is smaller than second order in coupling.
open scoped Topology in
open WaveOperators QuantumMechanics Filter in
example (P : Particle) (L : Localizer) (x : SpaceDHilbertSpace 3)
    (hx : L.Probe P x) (hn : ‖x‖ = 1) :
    Tendsto (fun c : ℝ => (1 - ‖P.S (L.couple c) x‖ ^ 2) / c ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  simpa only [hn, one_pow] using L.deficit_limit P hx

-- 3/4 in the bound subspace allows a late peak of (3/4)².
open scoped InnerProductSpace in
open Coulomb QuantumMechanics Filter in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3)
    (hb : ‖boundFilter A x‖ ^ 2 = 3 / 4) :
    limsup (fun t => ‖⟪x,propagator A t x⟫_ℂ‖ ^ 2) atTop = 9 / 16 := by
  rw [survival_limsup,hb]
  norm_num

-- An infinite wave packet that returns arbitrarily closely but never
-- exactly has time-averaged survival probability 1/3 at q = 1/2.
open scoped Topology InnerProductSpace in
open Coulomb QuantumMechanics Filter in
example (A : HydrogenAtom 3) (ha : 0 < A.k) :
    ∃ x : SpaceDHilbertSpace 3, ‖x‖ = 1 ∧ boundFilter A x = x ∧
      (∀ t : ℝ, t ≠ 0 → ∀ z : ℂ, propagator A t x ≠ z • x) ∧
      Tendsto (Spectral.timeMean (fun t => ‖⟪x,propagator A t x⟫_ℂ‖ ^ 2))
        (cocompact ℝ) (𝓝 (1/3)) := by
  have hq : 0 < (1/2 : ℝ) := by norm_num
  have hl : (1/2 : ℝ) < 1 := by norm_num
  obtain ⟨u,hu,hb,hp,_,_,_,hne⟩ := recurrent_aperiodic A ha hq hl
  refine ⟨u.val,hu,hb,hne,?_⟩
  have ht := geometric_survival A u.val ha hq hl hp
  rwa [show (1-1/2)/(1+1/2) = (1/3 : ℝ) by norm_num] at ht

-- At μ = U/2 the entire staggered pair ladder has zero grand energy.
open Hubbard in
example {G : Bonds (Fin 4)} {χ : Fin 4 → ℂ} (hc : Staggered G χ)
    (t : Couplings (Fin 4)) (n : Fermion.Count (Fin 4)) :
    grand G t 6 3 (etaState χ n) = 0 := by
  rw [etaState_energy hc]
  norm_num

-- A normalized asymptotic packet is sent to a normalized Coulomb
-- state in either direction. No low-momentum cutoff remains.
open QuantumMechanics WaveOperators in
example (A : HydrogenAtom 3) (d : Direction) (x : SpaceDHilbertSpace 3)
    (hx : ‖x‖ = 1) : ‖Dollard.wave A d x‖ = 1 :=
  (Dollard.norm_wave A d x).trans hx

-- If the initial vector has no sharp energy component, all compact
-- detector signals decay in mean, even for a singular continuous law.
open scoped Topology in
open Filter Spectral in
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : V →ₗ.[ℂ] V) (sa : IsSelfAdjoint T) (x : V)
    (hx : ∀ E : ℝ, event T sa {E} x = 0) (K : V →L[ℂ] V) (hk : IsCompactOperator K) :
    Tendsto (timeMean (fun t => ‖K (evolve T sa h t x)‖ ^ 2)) (cocompact ℝ) (𝓝 0) :=
  (rage_iff T sa h x).mp hx K hk

-- The Coulomb interaction precludes unmodified free comparison even
-- for one normalized packet.
open scoped Topology in
open Filter QuantumMechanics WaveOperators in
example (A : HydrogenAtom 3) (ha : A.k ≠ 0) (d : Direction) (x : SpaceDHilbertSpace 3)
    (hx : ‖x‖ = 1) :
    ¬ ∃ y, Tendsto (fun t => Dollard.ordinary A d t x) atTop (𝓝 y) := by
  rw [Dollard.ordinary_iff A d ha x]
  exact norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)

-- A four-site, two-pair state carries off-site coherence between
-- the first and last sites.
open scoped InnerProductSpace in
open Hubbard in
example (color : Fin 4 → Bool) :
    let u := etaState (signs color) (⟨2,by decide⟩ : Fermion.Count (Fin 4))
    1 / 4 ≤ ‖⟪u, pairCreate 0 (pairRemove 3 u)⟫_ℂ‖ :=
  half_filled_correlation (signs_unit color) ⟨2,by decide⟩ (by decide) (by decide)

open Hubbard in
example {ι : Type*} [LinearOrder ι] [Fintype ι] (χ : ι → ℂ) (n : Fermion.Count ι) :
    spinSq ι (etaState χ n) = 0 :=
  (etaState_singlet χ n).2

-- Exchange is exact on the complete two-spin register at twice the
-- quarter period. The half gate leaves no population on paired sites.
open Hubbard Hubbard.Dimer in
example (v : Bell.Space) (p : Site) :
    let U := Bounded.evolve h (H (Real.sqrt 3) 4)
    Projective.weight (doublon p) (U (BoseHubbard.Dimer.τ h 1) (register v)) = 0 ∧
    U (2 * BoseHubbard.Dimer.τ h 1) (register v) = register (swapBits v) := by
  simpa only [mul_one] using And.intro (no_leakage h zero_lt_one v p) (swap_pulse h zero_lt_one v)

open QuantumMechanics WaveOperators in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3) (hx : ‖x‖ = 1) :
    ‖Dollard.wave A .incoming x - Dollard.wave A .outgoing (Dollard.S A x)‖ ^ 2 =
      1 - ‖Dollard.S A x‖ ^ 2 := by
  rw [Dollard.S_defect,hx,one_pow]

-- Incoming and outgoing Coulomb asymptotes reconstruct exactly the
-- same continuum component of an arbitrary state.
open QuantumMechanics WaveOperators in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3) :
    Dollard.wave A .outgoing (Dollard.back A .outgoing x) =
    Dollard.wave A .incoming (Dollard.back A .incoming x) :=
  (Dollard.reconstruct A .outgoing x).trans (Dollard.reconstruct A .incoming x).symm

open QuantumMechanics WaveOperators in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3) (hx : ‖x‖ = 1) :
    ‖Dollard.S A x‖ = 1 := by
  have he := Dollard.S_reconstruct A x
  have hnorm := congrArg norm he
  rw [Dollard.norm_wave,Dollard.norm_wave,hx] at hnorm
  exact hnorm

-- For t = 1 and U = 8, the exchange lies in [15/32, 1/2].
open Hubbard.Dimer in
example : (15 : ℝ) / 32 ≤ exchange 1 8 ∧ exchange 1 8 ≤ 1 / 2 := by
  obtain ⟨ha,hb⟩ := exchange_approximation 1 (by norm_num : (0 : ℝ) < 8)
  constructor <;> linarith

open Hubbard.Dimer in
example (v : Bell.Space) (hv : ‖v‖ = 1) {s : ℝ} (hs : |s| ≤ 4 * h.val) :
    ‖Bounded.evolve h (H 1 16) s (register v) -
      Bounded.evolve h (effective (1/4)) s (register v)‖ ≤ 17/64 := by
  have ha := spin_approximation_window h (t := 1) (U := 16) (s := s) (C := 1)
    one_ne_zero (by norm_num) (by linarith) v
  rw [hv] at ha
  norm_num at ha ⊢
  exact ha

-- The pulse, both onsite rotations and the physical readout act
-- directly on Fock space, with no conditional renormalization.
example : Bell.chsh (Hubbard.Dimer.readout h 1) = 2 * Real.sqrt 2 :=
  Hubbard.Dimer.chsh_exact h zero_lt_one

-- The limiting atom at zero velocity is entirely due to binding.
open QuantumMechanics WaveOperators in
example (A : HydrogenAtom 3) (d : Direction) (x : SpaceDHilbertSpace 3)
    (hx : ‖x‖ = 1) (hb : Coulomb.boundFilter A x = x) :
    (Dollard.velocityLimit A d x hx : Measure (Space 3)).real {0} = 1 := by
  rw [Dollard.velocityLimit_zero,hb,hx,one_pow]

-- A continuous spectral state with arbitrarily accurate returns
-- in bounded gaps must vanish.
open Spectral in
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : V →ₗ.[ℂ] V) (sa : IsSelfAdjoint T) (x : V)
    (hc : ContinuousState T sa x) (hr : UniformReturn T sa h x) : x = 0 :=
  continuous_precompact_zero T sa h hc (recurrent_orbit T sa h hr)

-- For wave number 1 and Sommerfeld parameter 2, the right-angle
-- differential cross section is four times the backscattering value.
open scoped Real in
open Rutherford in
example : differential 1 2 (shiftAngle (π/2)) = 4 ∧
    differential 1 2 (shiftAngle π) = 1 := by
  rw [shiftAngle_eq,Real.cos_pi_div_two,shiftAngle_eq,Real.cos_pi]
  norm_num [differential_eq (ρ := 1) zero_lt_one (2 : ℝ) (by norm_num : (0 : ℝ) < 1/2),
    differential_eq (ρ := 1) zero_lt_one (2 : ℝ) zero_lt_one]

open scoped Real in
open Rutherford in
example : annulus 1 (-2) (π/2) π = 4 * π := by
  rw [annulus_eq zero_lt_one _ (half_pos Real.pi_pos)
    (half_le_self Real.pi_pos.le) le_rfl,shiftAngle_eq,shiftAngle_eq,
    Real.cos_pi_div_two,Real.cos_pi]
  ring

open Hubbard Hubbard.Dimer in
example (A B : Bool → Bell.Setting)
    (ha : ∀ i, chord (A i) (Bell.alice i) ≤ 1/20)
    (hb : ∀ i, chord (B i) (Bell.bob i) ≤ 1/20) :
    2 < measuredScore (register Bell.phi) A B := by
  have hn : 0 ≤ h.val / 100 := div_nonneg h.property.le (by norm_num)
  have hh := explicit_tolerance h (Real.sqrt 3 * 1) (4 * 1) (BoseHubbard.Dimer.τ h 1)
    zero_lt_one (e 2) (e_orthonormal.1 2) A B
    (by norm_num) (by rw [sub_self,abs_zero]; exact hn) (by rw [sub_self,abs_zero]; exact hn) ha hb
  have he := prepare_phi h zero_lt_one
  rw [prepare,mul_apply_eq_comp] at he
  rw [prepared,he] at hh
  exact hh

-- A time-independent Lindblad system always has at least one physical
-- zero mode, even with degenerate energy levels or a nontrivial kernel.
example (M : Lindblad.Model (Fin 3) (Fin 4)) :
    ∃ ρ : MState (Fin 3), M.generator ρ.m = 0 := by
  obtain ⟨ρ,hρ⟩ := M.exists_stationary
  exact ⟨ρ,(M.stationary_iff ρ).mp hρ⟩

-- Discarding probability 1/32 costs precisely 1/32 in trace norm.
open ContinuousLinearMap.TraceClass in
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) (hx : ∀ i, ‖x i‖ = 1) (p : ℕ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : HasSum p 1) (hF : ∑ i ∈ Finset.range 5, p i = 31/32) :
    ‖Ensemble.mixture x p - ∑ i ∈ Finset.range 5, (p i : ℂ) • rankOne (x i) (x i)‖ =
      1 / 32 := by
  rw [Ensemble.truncation_error x p hx hn hp,hF]
  norm_num

-- After one lifetime the excited population is divided by e and
-- the coherence by its square root.
open Lindblad.Damping in
example (ρ : MState (Fin 2)) :
    ((model h 1).channel 1 ρ).m 1 1 = (Real.exp (-1) : ℂ) * ρ.m 1 1 ∧
    ((model h 1).channel 1 ρ).m 0 1 = (Real.exp (-(1/2)) : ℂ) * ρ.m 0 1 := by
  rw [Lindblad.Damping.population,Lindblad.Damping.coherence,NNReal.coe_one,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

-- Unit-rate amplitude damping singles out one stationary qubit.
-- Pure dephasing preserves every diagonal qubit density matrix.
example (ρ : MState (Fin 2)) :
    ((Lindblad.Damping.model h 1).Stationary ρ ↔ ρ = Lindblad.Damping.ground) ∧
    ((Lindblad.Phase.model h 1).Stationary ρ ↔ ∀ i j, i ≠ j → ρ.m i j = 0) :=
  ⟨Lindblad.Damping.stationary_iff h 1 zero_lt_one ρ,
   Lindblad.Phase.stationary_iff h 1 zero_lt_one ρ⟩

-- At exp(βℏω)=2, each oscillator population is half its predecessor.
-- The second excited state has probability 1/8 and the mean is 3ℏω/2.
open Ensemble in
example (Q : Wave.Oscillator) {β : ℝ} (hβ : 0 < β)
    (hscale : Real.exp (β * Planck.spacing Q) = 2) :
    (law Q.system.resolution (canonical Q hβ) : Measure ℝ).real {Q.energy 2} = 1/8 ∧
    (∫ E, E ∂(law Q.system.resolution (canonical Q hβ) : Measure ℝ)) =
      3 * Planck.spacing Q / 2 := by
  rw [oscillator_level,oscillator_mean,Planck.ratio,neg_mul,Real.exp_neg,hscale]
  constructor <;> ring

-- Retaining five oscillator levels in this preparation omits 1/32 of
-- the state in trace norm, whereas its distance to the pure ground state is 1/2.
open Ensemble ContinuousLinearMap.TraceClass in
example (Q : Wave.Oscillator) {β : ℝ} (hβ : 0 < β)
    (hscale : Real.exp (β * Planck.spacing Q) = 2) :
    ‖oscillator Q β - ∑ n ∈ Finset.range 5, (Planck.weight Q β n : ℂ) •
      rankOne (Q.system.modes n) (Q.system.modes n)‖ = 1/32 ∧
    ‖oscillator Q β - rankOne (Q.system.modes 0) (Q.system.modes 0)‖ / 2 = 1/2 := by
  rw [oscillator_truncation Q hβ, oscillator_distance Q hβ, Planck.ratio, neg_mul,Real.exp_neg,
    hscale]
  norm_num

-- A geometric distribution with common ratio 1/2 has purity 1/3,
-- even on the full, infinite Hermite ladder.
open Ensemble ContinuousLinearMap.TraceClass in
example (Q : Wave.Oscillator) {β : ℝ} (hβ : 0 < β)
    (hscale : Real.exp (β * Planck.spacing Q) = 2) :
    trace (toOperator (oscillator Q β) • oscillator Q β) = (1 : ℂ) / 3 := by
  rw [oscillator_purity Q hβ, Planck.ratio, neg_mul,Real.exp_neg,hscale]
  norm_num

-- Doubling the absolute temperature multiplies the blackbody flux by 16.
open Planck in
example {a c k T : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    hemisphereFlux c (totalDensity a c k (2*T)) =
      16 * hemisphereFlux c (totalDensity a c k T) := by
  rw [stefan_boltzmann ha hc hk (mul_pos zero_lt_two hT),stefan_boltzmann ha hc hk hT]
  ring

-- Peak locations differ after changing coordinates, even in units where
-- h = c = k = T = 1.
open Planck in
example : frequencyPeak 1 1 1 < 1 / wavelengthPeak 1 1 1 1 :=
  peaks_distinct zero_lt_one zero_lt_one zero_lt_one zero_lt_one

open Planck in
example : 4.9651 < wienRoot 5 (by decide) ∧ wienRoot 5 (by decide) < 4.96515 := by
  constructor <;> linarith [wavelength_root_bounds.1,wavelength_root_bounds.2]

-- Repeated projective checks leave the same survival probability after
-- two lifetimes, for every positive number of equally spaced checks.
open Lindblad.Damping in
example (n : ℕ) (hn : 0 < n) :
    (model h 1).survival excited 2 n = Real.exp (-2) ∧
    (model h 1).survival excited 2 n < 1 := by
  refine ⟨?_,no_freezing h 1 (by norm_num) zero_lt_one n hn⟩
  rw [monitored_excited h 1 2 n hn]
  norm_num

-- A finite angular calculation controls the probability of every aperture
-- to one percentage point at angular moment at most four.
open QuantumMechanics WaveOperators.Dollard.Angular in
example (A : HydrogenAtom 3) (x : SpaceDHilbertSpace 3) (hx : ‖x‖ = 1)
    (hs : Sobolev A 1 x) (hm : moment A 1 x ≤ 4)
    {B : Set (Space 3)} (hB : MeasurableSet B) :
    |readout A x B - truncated A 399 x B| ≤ 1/100 := by
  refine (truncated_sobolev_error A 399 hs hB).trans ?_
  have hb : Real.sqrt (moment A 1 x) ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  rw [hx]
  norm_num
  linarith
