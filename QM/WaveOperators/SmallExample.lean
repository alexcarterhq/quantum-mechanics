module

public import QM.WaveOperators.SmallSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite square wells and barriers

Every finite-volume Borel region supports both a small barrier and a
small attractive well. A ball of any strictly positive radius is an
explicit example where the perturbation is nonzero in `L²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric QuantumMechanics
open scoped ENNReal

namespace QM.WaveOperators

namespace Potential

variable {E : Set (Space 3)} (hE : MeasurableSet E) (hfin : volume E ≠ ∞)

/-- The constant-height potential on a finite-volume region. -/
def step (c : ℝ) : Potential :=
  ⟨E.indicator (fun _ => c), memLp_indicator_const 2 hE.nullMeasurableSet c (.inr hfin)⟩

theorem step_integrable (c : ℝ) : Integrable (step hE hfin c).val :=
  (integrable_indicator_iff hE).mpr (integrableOn_const hfin)

theorem step_abs (c : ℝ) : (fun q => |(step hE hfin c).val q|) =
    E.indicator (fun _ => |c|) := by
  funext q
  by_cases hq : q ∈ E <;> simp [step, hq]

theorem step_bound (c : ℝ) : ∀ᵐ q ∂volume, |(step hE hfin c).val q| ≤ |c| := by
  refine Filter.Eventually.of_forall fun q => ?_
  by_cases hq : q ∈ E <;> simp [step, hq]

theorem step_integral (c : ℝ) :
    (∫ q, |(step hE hfin c).val q|) = volume.real E * |c| := by
  rw [step_abs, integral_indicator hE, setIntegral_const, smul_eq_mul]

theorem step_profile_sq (c : ℝ) :
    ‖(step hE hfin c).profile‖ ^ 2 = volume.real E * |c| ^ 2 := by
  rw [Coulomb.l2_norm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [(step hE hfin c).profile_ae] with q hq
  rw [hq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hq' : q ∈ E <;> simp [step, hq']

end Potential

namespace Particle

variable (P : Particle) {E : Set (Space 3)} (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
  {a : ℝ}

theorem step_small (ha : 0 < a) {c : ℝ}
    (hc : |c| * (a + 2 * P.dispersionConst 3 * volume.real E / Real.sqrt a) < P.h.val) :
    P.Small (Potential.step hE hfin c) := by
  refine ⟨Potential.step_integrable hE hfin c, |c|, a, abs_nonneg _,
    Potential.step_bound hE hfin c, ha, ?_⟩
  rw [Potential.step_integral]
  rw [P.dispersionConst_eq, Nat.cast_ofNat] at hc
  exact lt_of_eq_of_lt (by ring) hc

/-- Half the sufficient threshold at split time `a`. -/
def depth (a : ℝ) (E : Set (Space 3)) : ℝ :=
  P.h.val / (2 * (a + 2 * P.dispersionConst 3 * volume.real E / Real.sqrt a))

theorem depth_pos (ha : 0 < a) (E : Set (Space 3)) : 0 < P.depth a E := by
  have hd := P.dispersionConst_pos 3
  have hv : 0 ≤ volume.real E := measureReal_nonneg
  exact div_pos P.h.2 (by positivity)

theorem depth_small (ha : 0 < a) {c : ℝ} (hc : |c| ≤ P.depth a E) :
    P.Small (Potential.step hE hfin c) := by
  have hd := P.dispersionConst_pos 3
  have hv : 0 ≤ volume.real E := measureReal_nonneg
  have ht : 0 < a + 2 * P.dispersionConst 3 * volume.real E / Real.sqrt a := by positivity
  apply P.step_small hE hfin ha
  refine (mul_le_mul_of_nonneg_right hc ht.le).trans_lt ?_
  have he : P.depth a E * (a + 2 * P.dispersionConst 3 * volume.real E / Real.sqrt a) =
      P.h.val / 2 := by
    unfold depth
    field_simp
  rw [he]
  exact half_lt_self P.h.2

/-- A three-dimensional attractive square well, centered at `p`, radius
`r`, with the chosen small depth. The boundary convention is immaterial. -/
def ballWell (p : Space 3) (r a : ℝ) : Potential :=
  Potential.step (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
    (-P.depth a (ball p r))

theorem ballWell_val (p : Space 3) (r a : ℝ) (q : Space 3) :
    (P.ballWell p r a).val q = if dist q p < r then -P.depth a (ball p r) else 0 := by
  change (ball p r).indicator (fun _ => -P.depth a (ball p r)) q = _
  by_cases h : dist q p < r
  · rw [indicator_of_mem (mem_ball.mpr h), ite_eq_left h]
  · rw [indicator_of_notMem (mt mem_ball.mp h), ite_eq_right h]

theorem ballWell_small (p : Space 3) (r : ℝ) (ha : 0 < a) :
    P.Small (P.ballWell p r a) := by
  unfold ballWell
  apply P.depth_small measurableSet_ball measure_ball_lt_top.ne ha
  rw [abs_neg, abs_of_pos (P.depth_pos ha _)]

theorem ballWell_nonzero (p : Space 3) {r : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (P.ballWell p r a).profile ≠ 0 := by
  have hv : 0 < volume.real (ball p r) :=
    ENNReal.toReal_pos (measure_ball_pos volume p hr).ne' measure_ball_lt_top.ne
  have hd := P.depth_pos ha (ball p r)
  have hn : 0 < ‖(P.ballWell p r a).profile‖ ^ 2 := by
    rw [ballWell, Potential.step_profile_sq, abs_neg, abs_of_pos hd]
    exact mul_pos hv (sq_pos_of_pos hd)
  exact fun h => by simp [h] at hn

theorem ballWell_complete (p : Space 3) (r : ℝ) (ha : 0 < a) (d : Direction) :
    Function.Surjective (P.wave (P.ballWell p r a) d).W :=
  P.small_surjective _ (P.ballWell_small p r ha) d

theorem ballWell_continuousSpectrum (p : Space 3) (r : ℝ) (ha : 0 < a) :
    (P.total (P.ballWell p r a)).continuousSpectrum = Complex.ofReal '' Ici (0 : ℝ) :=
  P.small_continuousSpectrum _ (P.ballWell_small p r ha)

end Particle
end QM.WaveOperators
