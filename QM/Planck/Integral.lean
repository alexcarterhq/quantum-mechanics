module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Planck integral

For a positive scale a, expand the Bose factor as a series of exponentials,
integrate each term and justify the exchange by absolute integrability.
The value of ζ(4) gives an exact constant.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Real Set MeasureTheory

variable {a x : ℝ}

/-- Index n starts at zero and labels the (n+1)st term of the geometric expansion. -/
def radiationTerm (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ 3 * Real.exp (-(((n : ℝ) + 1) * a * x))

theorem planck_series (ha : 0 < a) (hx : 0 < x) :
    HasSum (fun n => radiationTerm a n x) (x ^ 3 / (Real.exp (a * x) - 1)) := by
  have ht := mul_pos ha hx
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hs := ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-(a * x)))).mul_left (x ^ 3)
  have he : Real.exp (-(a * x)) * (1 - Real.exp (-(a * x)))⁻¹ =
      1 / (Real.exp (a * x) - 1) := by
    have hp := Real.exp_pos (a * x)
    have hp' := Real.one_lt_exp_iff.mpr ht
    rw [Real.exp_neg]
    field_simp
  rw [he, ← mul_div_assoc, mul_one] at hs
  exact hs.congr_fun fun n => by
    rw [radiationTerm, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    ring

private theorem integral_cube_exp (ha : 0 < a) :
    ∫ x : ℝ in Ioi 0, x ^ 3 * Real.exp (-(a * x)) = 6 / a ^ 4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 : ℕ) + 1) (by norm_num) ha
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [show ((3 : ℕ) : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

theorem integral_radiationTerm (ha : 0 < a) (n : ℕ) :
    ∫ x : ℝ in Ioi 0, radiationTerm a n x = 6 / (((n : ℝ) + 1) * a) ^ 4 :=
  integral_cube_exp (mul_pos (by positivity) ha)

theorem integrable_radiationTerm (ha : 0 < a) (n : ℕ) :
    IntegrableOn (radiationTerm a n) (Ioi 0) := by
  by_contra h
  have he := integral_undef h
  rw [integral_radiationTerm ha n] at he
  exact (show 0 < 6 / (((n : ℝ) + 1) * a) ^ 4 by positivity).ne' he

/-- Sum of the term integrals. -/
theorem radiationTerm_integrals (ha : 0 < a) :
    HasSum (fun n => ∫ x : ℝ in Ioi 0, radiationTerm a n x) (π ^ 4 / (15 * a ^ 4)) := by
  have hs := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_four).mul_left (6 / a ^ 4)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 4 ≠ 0),
    div_zero, sub_zero] at hs
  rw [show 6 / a ^ 4 * (π ^ 4 / 90) = π ^ 4 / (15 * a ^ 4) by ring] at hs
  exact hs.congr_fun fun n => by
    rw [integral_radiationTerm ha n, Nat.cast_add, Nat.cast_one, mul_pow]
    field_simp

private theorem radiationTerm_norm (ha : 0 < a) :
    Summable (fun n => ∫ x : ℝ in Ioi 0, ‖radiationTerm a n x‖) := by
  refine (radiationTerm_integrals ha).summable.congr fun n => ?_
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx) 3)
    (Real.exp_pos _).le)).symm

/-- The Planck integral at arbitrary positive scale. -/
theorem planck_integral (ha : 0 < a) :
    ∫ x : ℝ in Ioi 0, x ^ 3 / (Real.exp (a * x) - 1) = π ^ 4 / (15 * a ^ 4) := by
  have hs := hasSum_integral_of_summable_integral_norm
    (integrable_radiationTerm ha) (radiationTerm_norm ha)
  refine Eq.trans ?_ (hs.unique (radiationTerm_integrals ha))
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  exact fun _ hx => (planck_series ha hx).tsum_eq.symm

theorem planck_integrable (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 3 / (Real.exp (a * x) - 1)) (Ioi 0) := by
  by_contra h
  have he := integral_undef h
  rw [planck_integral ha] at he
  exact (show 0 < π ^ 4 / (15 * a ^ 4) by positivity).ne' he

end QM.Planck
