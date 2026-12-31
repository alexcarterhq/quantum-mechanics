module

public import QM.Adiabatic.Propagator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator distances between spin rotations

At fixed axis the distance depends only on the difference of the angles.
At fixed angle the distance is bounded by the Euclidean change of axis.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

theorem rotation_distance (A : Op) (ha : IsSelfAdjoint A) (h₂ : A * A = 1) (x y : ℝ) :
    ‖rotation A x - rotation A y‖ = 2 * |Real.sin ((x - y) / 4)| := by
  have hu : A ∈ unitary Op := by
    rw [Unitary.mem_iff, ha.star_eq]
    exact ⟨h₂, h₂⟩
  have ht := rotation_mem_unitary ha h₂ (-(x + y) / 2)
  have hs (z : ℂ) : (-z) • A = -(z • A) := by
    apply ContinuousLinearMap.ext
    intro v
    change (-z) • (A v) = -(z • A v)
    exact neg_smul z (A v)
  rw [← CStarRing.norm_mul_mem_unitary _ ht, sub_mul, ← rotation_add h₂, ← rotation_add h₂,
    rotation, rotation, show (x + -(x + y) / 2) / 2 = (x - y) / 4 by ring,
    show (y + -(x + y) / 2) / 2 = -((x - y) / 4) by ring, Real.cos_neg, Real.sin_neg,
    add_sub_add_left_eq_sub, Complex.ofReal_neg, mul_neg, hs, sub_neg_eq_add, ← two_smul ℝ]
  erw [norm_smul, norm_smul, CStarRing.norm_of_mem_unitary hu, mul_one, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]

theorem rotation_angle_bound (A : Op) (ha : IsSelfAdjoint A) (h₂ : A * A = 1) (x y : ℝ) :
    ‖rotation A x - rotation A y‖ ≤ |x - y| / 2 := by
  rw [rotation_distance A ha h₂]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

theorem rotation_axis_bound (A B : Op) (x : ℝ) :
    ‖rotation A x - rotation B x‖ ≤ ‖A - B‖ := by
  rw [rotation, rotation, add_sub_add_left_eq_sub]
  erw [← smul_sub, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem axis_norm_sq (x y z : ℝ) : ‖axis x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [CStarRing.norm_sq, (isSelfAdjoint_axis x y z).star_eq, axis_square]
  erw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2)]

theorem frequency_shift {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    frequency ω Ω - ω = Ω ^ 2 / (frequency ω Ω + ω) := by
  rw [eq_div_iff (add_pos (frequency_pos hw Ω) hw).ne', mul_comm, ← sq_sub_sq, frequency_sq,
    add_sub_cancel_right]

theorem effectiveAxis_distance {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    ‖effectiveAxis ω Ω - pauliZ‖ ^ 2 =
      2 * Ω ^ 2 / (frequency ω Ω * (frequency ω Ω + ω)) := by
  have h : effectiveAxis ω Ω - pauliZ =
      axis (-Ω / frequency ω Ω) 0 (ω / frequency ω Ω - 1) := by
    rw [effectiveAxis, axis_eq, axis_eq, Complex.ofReal_sub, Complex.ofReal_one]
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply, add_apply, smul_apply, sub_smul, one_smul, add_sub_assoc]
  rw [h, axis_norm_sq]
  calc
    _ = 2 * (1 - ω / frequency ω Ω) := by nlinarith [effective_unit hw Ω]
    _ = 2 * ((frequency ω Ω - ω) / frequency ω Ω) := by
      rw [sub_div, div_self (frequency_pos hw Ω).ne']
    _ = _ := by
      rw [frequency_shift hw, div_div, mul_comm (frequency ω Ω + ω), mul_div_assoc]

theorem effectiveAxis_bound {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    ‖effectiveAxis ω Ω - pauliZ‖ ≤ |Ω| / ω := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [effectiveAxis_distance hw, div_pow, sq_abs]
  have hg := frequency_ge ω Ω
  calc
    _ ≤ 2 * Ω ^ 2 / (ω * (ω + ω)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hg (add_le_add_left hg ω) (by positivity) (frequency_pos hw Ω).le)
    _ = _ := by field_simp; ring

end QM.Adiabatic
end
