module

public import QM.WaveOperators.DollardWave
import Mathlib.Tactic.Ring

/-!
# Intertwining with physical time translation

The logarithmic multiplier has no group law in physical time. Its
increment under a fixed time translation tends to zero. This yields
exact time covariance of the limiting wave operators.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A
local notation "U₀" => Particle.reference (particle A) 3

/-- Pull the pure logarithmic multiplier back to position space. -/
def shift (r : ℝ) (x : H) : H := (F).symm ((modifier A).U r (F x))

theorem fourier_shift (r : ℝ) (x : H) :
    F (shift A r x) = (modifier A).U r (F x) := (F).apply_symm_apply _

theorem shift_dist (r : ℝ) (x y : H) : dist (shift A r x) (shift A r y) = dist x y := by
  rw [shift, shift, (F).symm.isometry.dist_eq, Dynamics.dist_map, (F).isometry.dist_eq]

theorem shift_norm (r : ℝ) (x : H) : ‖shift A r x‖ = ‖x‖ := by
  rw [shift, LinearIsometryEquiv.norm_map, Dynamics.norm, LinearIsometryEquiv.norm_map]

theorem shift_add (r s : ℝ) (x : H) :
    shift A r (shift A s x) = shift A (r+s) x := by
  apply (F).injective
  rw [fourier_shift, fourier_shift, Dynamics.compose, fourier_shift]

theorem shift_zero (x : H) : shift A 0 x = x := by
  rw [shift, Dynamics.zero, LinearIsometryEquiv.symm_apply_apply]

theorem shift_continuous (x : H) : Continuous (fun r => shift A r x) :=
  (F).symm.continuous.comp ((modifier A).group.continuous (F x))

theorem shift_commutes (r s : ℝ) (x : H) :
    (U₀).U s (shift A r x) = shift A r ((U₀).U s x) := by
  apply (F).injective
  rw [fourier_shift]
  apply Lp.ext
  refine ((P).free_frequency s _).trans (EventuallyEq.trans ?_ (modifier_ae A r _).symm)
  rw [fourier_shift]
  filter_upwards [modifier_ae A r (F x), (P).free_frequency s x] with ξ h₁ h₂
  rw [h₁, h₂, mul_left_comm]

theorem compare_shift (t : ℝ) (x : H) :
    compare A d t x = comparison (atom A) U₀ (d.time t) (shift A (d.time (Real.log t)) x) :=
  rfl

theorem log_increment (s : ℝ) :
    Tendsto (fun t => Real.log (t + s) - Real.log t) atTop (𝓝 0) := by
  have hc : Tendsto (fun t : ℝ => 1 + s / t) atTop (𝓝 1) := by
    have ht : Tendsto (fun t : ℝ => s / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using ht.const_add 1
  have hl := hc.log one_ne_zero
  rw [Real.log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-s)] with t ht hs
  rw [← Real.log_div (by linarith : t + s ≠ 0) ht.ne', add_div, div_self ht.ne']

theorem shift_increment (x : H) (s : ℝ) :
    Tendsto (fun t => dist (shift A (d.time (Real.log (t+s))) x)
      (shift A (d.time (Real.log t)) x)) atTop (𝓝 0) := by
  have ht := ((shift_continuous A x).comp d.continuous).continuousAt.tendsto.comp
    (log_increment s)
  simp only [Function.comp_apply, Direction.time_zero, shift_zero] at ht
  refine (tendsto_iff_dist_tendsto_zero.mp ht).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [← shift_dist A (-(d.time (Real.log t))) _ (shift A (d.time (Real.log t)) x),
    shift_add, shift_add, neg_add_cancel, shift_zero,
    show -(d.time (Real.log t)) + d.time (Real.log (t+s)) =
      d.time (Real.log (t+s) - Real.log t) by cases d <;> simp [Direction.time] <;> ring]

theorem compare_translate (r t : ℝ) (x : H) :
    (atom A).U r (compare A d (t + d.time r) x) =
      comparison (atom A) U₀ (d.time t)
        (shift A (d.time (Real.log (t + d.time r))) ((U₀).U r x)) := by
  rw [compare_shift, comparison_apply, Direction.time_add, Direction.time_time,
    Dynamics.compose, show r + -(d.time t+r) = -(d.time t) by ring,
    ← Dynamics.compose, shift_commutes, comparison_apply]

/-- Exact intertwining for both modified wave operators. -/
theorem intertwines (r : ℝ) (x : H) :
    (atom A).U r (wave A d x) = wave A d ((U₀).U r x) := by
  have ht := ((atom A).U r).continuous.continuousAt.tendsto.comp
    ((converges A d x).comp (tendsto_atTop_add_const_right atTop (d.time r) tendsto_id))
  apply tendsto_nhds_unique (f := fun t => compare A d t ((U₀).U r x)) _ (converges A d _)
  apply ht.congr_dist
  refine (shift_increment A d ((U₀).U r x) (d.time r)).congr' ?_
  filter_upwards with t
  simp only [Function.comp_apply, id_eq, compare_translate, compare_shift A d t,
    dist_comparison]

end QM.WaveOperators.Dollard
