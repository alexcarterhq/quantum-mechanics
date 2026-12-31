module

public import QM.Adiabatic.Counterdiabatic
public import QM.Adiabatic.RotationBounds
public import QM.Adiabatic.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the bare and transitionless dynamics

The spin direction gives a bounded error in the rotating frame. The shift
in precession frequency also gives an error that grows with observation
time. Together they give a uniform bound on the full unitary for a path
of fixed length completed in a given runtime.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin Filter Asymptotics
open scoped Topology

theorem frequency_shift_bound {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    frequency ω Ω - ω ≤ Ω ^ 2 / (2 * ω) := by
  rw [frequency_shift hw]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [frequency_ge ω Ω])

theorem comparison_bound {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    ‖propagator ω Ω t - assistedPropagator ω Ω t‖ ≤
      |Ω| / ω + (Ω ^ 2 / (2 * ω)) * |t| / 2 := by
  rw [propagator, assistedPropagator, ← mul_sub,
    CStarRing.norm_mem_unitary_mul _ (frame_unitary Ω t), effective]
  rw [← dist_eq_norm]
  refine (dist_triangle _ (rotation pauliZ (frequency ω Ω * t)) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine
    (add_le_add ((rotation_axis_bound _ _ _).trans (effectiveAxis_bound hw Ω)) ?_)
  refine (rotation_angle_bound _ isSelfAdjoint_pauliZ pauliZ_sq _ _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (frequency_ge ω Ω))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (frequency_shift_bound hw Ω) (abs_nonneg _)) zero_le_two

def ideal (ω θ τ s : ℝ) : Op := frame θ s * rotation pauliZ (ω * (τ * s))

theorem ideal_eq (ω θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    ideal ω θ τ s = assistedPropagator ω (θ / τ) (τ * s) := by
  rw [ideal, assistedPropagator, frame_scaled θ hτ]

theorem ideal_intertwines (ω θ τ s : ℝ) :
    ideal ω θ τ s * ground θ 0 = ground θ s * ideal ω θ τ s := by
  rw [ideal, ground_zero, mul_assoc, rotation_z_commutes,
    ← mul_assoc (ground θ s), frame_intertwines, mul_assoc]

theorem scaled_comparison_bound {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (s : ℝ) :
    ‖scaled ω θ τ s - ideal ω θ τ s‖ ≤
      (|θ| + θ ^ 2 * |s| / 4) / ω * (1 / τ) := by
  rw [scaled, ideal_eq ω θ hτ]
  refine (comparison_bound hw (θ / τ) (τ * s)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos hτ]
  field_simp
  ring

theorem run_comparison_bound {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖scaled ω θ τ s - ideal ω θ τ s‖ ≤
      (|θ| + θ ^ 2 / 4) / ω * (1 / τ) := by
  refine (scaled_comparison_bound hw θ hτ s).trans ?_
  rw [abs_of_nonneg hs.1]
  gcongr
  exact mul_le_of_le_one_right (sq_nonneg _) hs.2

theorem comparison_isBigO {ω : ℝ} (hw : 0 < ω) (θ s : ℝ) :
    (fun τ => scaled ω θ τ s - ideal ω θ τ s) =O[atTop] (fun τ => 1 / τ) := by
  refine IsBigO.of_bound ((|θ| + θ ^ 2 * |s| / 4) / ω) ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hτ)]
  exact scaled_comparison_bound hw θ hτ s

theorem tendsto_comparison {ω : ℝ} (hw : 0 < ω) (θ s : ℝ) :
    Tendsto (fun τ => scaled ω θ τ s - ideal ω θ τ s) atTop (𝓝 0) :=
  (comparison_isBigO hw θ s).trans_tendsto (tendsto_const_nhds.div_atTop tendsto_id)

end QM.Adiabatic
end
