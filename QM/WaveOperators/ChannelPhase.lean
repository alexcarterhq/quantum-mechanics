module

public import QM.WaveOperators.Channel
public import QM.WaveOperators.DollardSpectral
public import QM.WaveOperators.VelocityProjection
import Mathlib.Tactic.FieldSimp

/-!
# The Dollard phase as a bounded function of free kinetic energy

The angular channels used below need no choice of spherical coordinates.
The logarithmic phase preserves every closed reducing subspace of the
free Hamiltonian, even though its generator is unbounded at zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants QM.Symmetry
open scoped Topology InnerProductSpace ENNReal

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3)
local notation "P" => particle A
local notation "T" => Coulomb.hamiltonian A
local notation "hT" => Coulomb.closure_self_adjoint A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

def phaseOfEnergy (r e : ℝ) : ℂ := phase ℏ r (-A.k * (Real.sqrt (2 * e / (P).mass))⁻¹)

theorem phaseOfEnergy_measurable (r : ℝ) : Measurable (phaseOfEnergy A r) := by
  unfold phaseOfEnergy phase
  fun_prop

theorem phaseOfEnergy_bounded (r : ℝ) : ∃ C : ℝ, ∀ e, ‖phaseOfEnergy A r e‖ ≤ C :=
  ⟨1, fun _ => (norm_phase _ _ _).le⟩

theorem phaseOfEnergy_eq (r : ℝ) (ξ : Space 3) :
    phaseOfEnergy A r ((P).energy ξ) = phase ℏ r (symbol A ξ) := by
  have hv : 2 * (P).energy ξ / (P).mass = ‖(P).velocity ξ‖ ^ 2 := by
    have := (P).mass_pos
    rw [← (P).kinetic_velocity, Particle.kinetic]
    field_simp
  rw [phaseOfEnergy, hv, Real.sqrt_sq (norm_nonneg _), symbol_eq]

theorem shift_expectation (r : ℝ) (x : H) :
    ⟪x, shift A r x⟫_ℂ = ∫ e, phaseOfEnergy A r e ∂(Spectral.resolution K hK).diagonalMeasure x := by
  rw [(P).energy_map, integral_map ((P).energy_continuous 3).measurable.aemeasurable
    (phaseOfEnergy_measurable A r).aestronglyMeasurable,
    ← (F).inner_map_map, fourier_shift, L2.inner_def]
  let v := F x
  have hm : AEMeasurable (fun ξ => ENNReal.ofReal (‖v ξ‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [density, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [modifier_ae A r v] with ξ hξ
  change ⟪v ξ, (modifier A).U r v ξ⟫_ℂ =
    (ENNReal.ofReal (‖v ξ‖ ^ 2)).toReal • phaseOfEnergy A r ((P).energy ξ)
  rw [hξ, phaseOfEnergy_eq, RCLike.inner_apply, ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.real_smul]
  change _ * v ξ * (starRingEnd ℂ) (v ξ) = _
  rw [mul_assoc, Complex.mul_conj', Complex.ofReal_pow, mul_comm]

theorem shift_eq_boundedFunction (r : ℝ) (x : H) :
    shift A r x = boundedFunction K hK (phaseOfEnergy_measurable A r)
      (phaseOfEnergy_bounded A r) x := by
  let C : H →L[ℂ] H := (F).symm.toLinearIsometry.toContinuousLinearMap.comp
    (((modifier A).U r).comp (F).toLinearIsometry.toContinuousLinearMap)
  let B := boundedFunction K hK (phaseOfEnergy_measurable A r) (phaseOfEnergy_bounded A r)
  have he : C.toLinearMap = B.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro y
    change ⟪shift A r y, y⟫_ℂ = ⟪B y, y⟫_ℂ
    have hz : ⟪y, shift A r y⟫_ℂ = ⟪y, B y⟫_ℂ := by
      unfold B
      rw [boundedFunction_expectation, shift_expectation]
    exact (inner_conj_symm (shift A r y) y).symm.trans
      ((congrArg (starRingEnd ℂ) hz).trans (inner_conj_symm (B y) y))
  exact DFunLike.congr_fun he x

/-- Every simultaneous reducing channel is invariant under both
Dollard wave operators. A real resolvent at just one common parameter
is enough to test this condition. -/
theorem wave_preserves (d : Direction) {E : ℝ} {L : Submodule ℂ H}
    (he : (E : ℂ) ∈ (T).resolventSet) (hf : (E : ℂ) ∈ (K).resolventSet)
    (hc : IsClosed (L : Set H)) (ht : ∀ x ∈ L, (T).resolventLM (E : ℂ) x ∈ L)
    (hk : ∀ x ∈ L, (K).resolventLM (E : ℂ) x ∈ L) {x : H} (hx : x ∈ L) :
    wave A d x ∈ L := by
  refine hc.mem_of_tendsto (converges A d x) (Eventually.of_forall fun t => ?_)
  rw [compare_shift, comparison_apply, shift_eq_boundedFunction]
  exact Channel.evolve_mem T hT he hc ht ℏ _ (Channel.evolve_mem K hK hf hc hk ℏ _
    (Channel.boundedFunction_mem K hK hf hc hk _ _ hx))

end QM.WaveOperators.Dollard
