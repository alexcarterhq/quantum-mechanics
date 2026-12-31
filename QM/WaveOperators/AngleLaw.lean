module

public import QM.WaveOperators.Nontrivial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Joint energy and angular measurements

The direction cosine is zero at zero velocity. This singleton has zero
frequency measure for every state. The joint energy and angular law
determines the component of cyclic frequency along the chosen axis,
including its sign.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace Real
open scoped InnerProductSpace ENNReal

namespace QM.WaveOperators

variable {n : ℕ}

/-- Cosine of the angle made with `a`, extended by zero at the origin. -/
def directionCos (a v : Space n) : ℝ := ⟪a, v⟫_ℝ / (‖a‖ * ‖v‖)

theorem directionCos_measurable (a : Space n) : Measurable (directionCos a) := by
  unfold directionCos
  fun_prop

theorem directionCos_le (a v : Space n) : |directionCos a v| ≤ 1 := by
  by_cases h : ‖a‖ * ‖v‖ = 0
  · simp [directionCos, h]
  have hp := (mul_nonneg (norm_nonneg a) (norm_nonneg v)).lt_of_ne (Ne.symm h)
  rw [directionCos, abs_div, abs_of_pos hp, div_le_one hp]
  exact norm_inner_le_norm (𝕜 := ℝ) _ _

theorem directionCos_scale (a v : Space n) {c : ℝ} (hc : 0 < c) :
    directionCos a (c • v) = directionCos a v := by
  rw [directionCos, directionCos, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc.le,
    mul_left_comm ‖a‖, mul_div_mul_left _ _ hc.ne']

theorem directionCos_reconstruct (a v : Space n) :
    ‖a‖ * ‖v‖ * directionCos a v = ⟪a, v⟫_ℝ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hv : v = 0
  · simp [hv]
  exact mul_div_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hv))

theorem detector_inter {E F : Set (Space n)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (x : SpaceDHilbertSpace n) :
    detector hE (detector hF x) = detector (hF.inter hE) x := by
  apply Lp.ext
  filter_upwards [detector_ae hE (detector hF x), detector_ae hF x,
    detector_ae (hF.inter hE) x] with q h₁ h₂ h₃
  by_cases he : q ∈ E <;> by_cases hf : q ∈ F <;> simp [h₁, h₂, h₃, he, hf]

theorem detector_compl {E : Set (Space n)} (hE : MeasurableSet E)
    (x : SpaceDHilbertSpace n) :
    detector hE.compl x = x - detector hE x := by
  apply Lp.ext
  filter_upwards [detector_ae hE.compl x, detector_ae hE x,
    Lp.coeFn_sub x (detector hE x)] with q h₁ h₂ h₃
  rw [h₁, h₃, Pi.sub_apply, h₂]
  by_cases he : q ∈ E <;> simp [he]

namespace Particle

variable (P : Particle) (a : Space n)

instance velocityLaw_finite (x : SpaceDHilbertSpace n) : IsFiniteMeasure (P.velocityLaw x) := by
  unfold velocityLaw
  infer_instance

def angularLaw (x : SpaceDHilbertSpace n) : Measure ℝ :=
  (P.velocityLaw x).map (directionCos a)

instance angularLaw_finite (x : SpaceDHilbertSpace n) : IsFiniteMeasure (P.angularLaw a x) := by
  unfold angularLaw
  infer_instance

theorem angularLaw_real {E : Set ℝ} (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    (P.angularLaw a x).real E = (P.velocityLaw x).real (directionCos a ⁻¹' E) := by
  rw [Measure.real, angularLaw, Measure.map_apply (directionCos_measurable a) hE]
  rfl

/-- Energy and directional cosine, in that order. -/
def jointLaw (x : SpaceDHilbertSpace n) : Measure (ℝ × ℝ) :=
  (P.velocityLaw x).map (fun v => (P.kinetic v, directionCos a v))

instance jointLaw_finite (x : SpaceDHilbertSpace n) : IsFiniteMeasure (P.jointLaw a x) := by
  unfold jointLaw
  infer_instance

theorem velocityProjection_inter {E F : Set (Space n)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (x : SpaceDHilbertSpace n) :
    P.velocityProjection hE (P.velocityProjection hF x) = P.velocityProjection (hF.inter hE) x := by
  apply (fourierUnitary n).injective
  rw [P.fourier_velocityProjection, P.fourier_velocityProjection,
    P.fourier_velocityProjection, detector_inter]
  rfl

theorem velocityProjection_compl {E : Set (Space n)} (hE : MeasurableSet E)
    (x : SpaceDHilbertSpace n) :
    P.velocityProjection hE.compl x = x - P.velocityProjection hE x := by
  apply (fourierUnitary n).injective
  rw [map_sub, P.fourier_velocityProjection, P.fourier_velocityProjection,
    ← detector_compl]

/-- Joint-event probability equals angular weight after energy selection
without dividing by the energy selection probability. -/
theorem jointLaw_rectangle {B E : Set ℝ} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (x : SpaceDHilbertSpace n) :
    P.jointLaw a x (B ×ˢ E) =
      P.angularLaw a (Spectral.event (P.free n) (P.free_selfAdjoint n) B x) E := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (P.jointLaw a x).real _ = (P.angularLaw a _).real _
  rw [P.angularLaw_real a hE, ← P.velocityProjection_energy n hB,
    ← P.velocityProjection_weight (hE.preimage (directionCos_measurable a)),
    P.velocityProjection_inter, P.velocityProjection_weight]
  unfold jointLaw
  rw [Measure.real, Measure.map_apply
    ((P.kinetic_measurable n).prodMk (directionCos_measurable a)) (hB.prod hE)]
  rfl

variable (V : Potential)

/-- Since scattering commutes with every energy projection, preserving
angular statistics on all inputs also preserves the joint statistics. -/
theorem jointLaw_of_angularLaw (u : Space 3)
    (h : ∀ x, P.angularLaw u (P.S V x) = P.angularLaw u x) (x : SpaceDHilbertSpace 3) :
    P.jointLaw u (P.S V x) = P.jointLaw u x := by
  apply Measure.ext_prod
  intro B E hB hE
  rw [P.jointLaw_rectangle _ hB hE, P.jointLaw_rectangle _ hB hE, ← P.S_energy V x hB, h]

end Particle
end QM.WaveOperators
