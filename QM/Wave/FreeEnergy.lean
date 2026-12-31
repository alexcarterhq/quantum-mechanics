module

public import QM.Wave.SpectralBridge
public import QM.Wave.SpectralVariance

/-!
# Kinetic energy as a measured quantity

The full energy measure of a free state is the pushforward of its momentum
law. Its first and second moments test different domains. The first moment
is computed on the form domain D(P), including states outside D(H).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace QM.Wave.FreeParticle

variable (P : FreeParticle)

/-- The finite measure from the energy spectral resolution. It is a
probability measure on every unit state, even outside D(H). -/
abbrev measureEnergy (ψ : Hilbert) : Measure ℝ :=
  (Spectral.resolution P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op).diagonalMeasure ψ

/-- Kinetic energy is a function of physical momentum. -/
theorem energy_measure_of_momentum (ψ : Hilbert) :
    P.measureEnergy ψ = (P.measureMomentum ψ).map (fun q => q ^ 2 / (2 * P.mass)) := by
  rw [measureEnergy, P.hamiltonian_measure, measureMomentum, momentumLaw,
    Measure.map_map (by fun_prop) P.momentum_continuous.measurable]
  rfl

theorem measureEnergy_propagator (t : ℝ) (ψ : Hilbert) :
    P.measureEnergy (P.propagator t ψ) = P.measureEnergy ψ := by
  rw [P.energy_measure_of_momentum, P.measureMomentum_propagator, P.energy_measure_of_momentum]

private theorem integrable_div_pos {μ : Measure ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun q => f q / r) μ ↔ Integrable f μ := by
  refine ⟨fun h => ?_, fun h => h.div_const r⟩
  exact (h.mul_const r).congr (Eventually.of_forall fun q => div_mul_cancel₀ _ hr.ne')

/-- The finite-mean-energy domain for a free particle. -/
theorem integrable_energy_iff (ψ : Hilbert) :
    Integrable id (P.measureEnergy ψ) ↔ ψ ∈ P.momentumOperator.domain := by
  rw [P.energy_measure_of_momentum, integrable_map_measure
    measurable_id.aestronglyMeasurable (by fun_prop),
    Spectral.domain_iff_second_moment P.momentumOperator P.momentumOperator_selfAdjoint,
    P.momentum_measure]
  exact integrable_div_pos (mul_pos zero_lt_two P.mass_pos)

/-- The operator domain requires a finite fourth momentum moment. -/
theorem mem_hamiltonian_iff_momentum_fourth (ψ : Hilbert) :
    ψ ∈ P.hamiltonian.op.domain ↔
      Integrable (fun q : ℝ => q ^ 4) (P.measureMomentum ψ) := by
  rw [Spectral.domain_iff_second_moment P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op]
  change Integrable _ (P.measureEnergy ψ) ↔ _
  rw [P.energy_measure_of_momentum, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, div_pow, ← pow_mul]
  exact integrable_div_pos (sq_pos_of_pos (mul_pos zero_lt_two P.mass_pos))

/-- Mean energy as a quadratic form on the momentum domain. -/
theorem energy_integral {ψ : Hilbert} (hp : ψ ∈ P.momentumOperator.domain) :
    (∫ E, E ∂P.measureEnergy ψ) = ‖P.momentumOperator ⟨ψ, hp⟩‖ ^ 2 / (2 * P.mass) := by
  rw [P.energy_measure_of_momentum, integral_map (by fun_prop) (by fun_prop), integral_div]
  have hi := (Spectral.domain_iff_second_moment P.momentumOperator
    P.momentumOperator_selfAdjoint ψ).mp hp
  rw [P.momentum_measure] at hi
  have hm := P.momentum_moment_norm hp 0
  simp only [quadraticMoment, sub_zero, Complex.ofReal_zero, zero_smul] at hm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at hm
  exact congrArg (· / (2 * P.mass)) ((ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp hm)

end QM.Wave.FreeParticle
