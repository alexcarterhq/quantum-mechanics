module

public import QM.Planck.Displacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified decimal enclosures of both Wien roots

Apply the exponential series and its remainder bound at x/5 and take
fifth powers. The displayed decimal endpoints are exact rationals.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

private def lowerBase (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range 8, (x / 5) ^ m / m.factorial

private def upperBase (x : ℝ) : ℝ :=
  lowerBase x + (x / 5) ^ 8 * (8 + 1) / ((8 : ℕ).factorial * (8 : ℝ))

private theorem exp_fifths (x : ℝ) : Real.exp (x / 5) ^ 5 = Real.exp x := by
  rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (x / 5) = x by norm_num; ring]

private theorem exp_below {x : ℝ} (hx : 0 < x) :
    lowerBase x ^ 5 ≤ Real.exp x := by
  rw [← exp_fifths]
  apply pow_le_pow_left₀ _ (Real.sum_le_exp_of_nonneg (by positivity) 8)
  exact Finset.sum_nonneg fun _ _ => by positivity

private theorem exp_above {x : ℝ} (hx : 0 < x) (hu : x ≤ 5) :
    Real.exp x ≤ upperBase x ^ 5 := by
  rw [← exp_fifths]
  have h : x / 5 ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 5)).mpr hu
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  simpa only [upperBase, lowerBase, Nat.cast_ofNat] using
    Real.exp_bound' (by positivity) h (by decide : 0 < 8)

private theorem scaled_slope (n : ℕ) (x : ℝ) :
    peakSlope n x * Real.exp x = (n - x) * Real.exp x - n := by
  rw [peakSlope, Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  ring

private theorem enclose_root {n : ℕ} (hn : 1 < n) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : x ≤ n) (hb : y ≤ n) (hu : y ≤ 5)
    (left : (n : ℝ) < (n - x) * lowerBase x ^ 5)
    (right : (n - y) * upperBase y ^ 5 < (n : ℝ)) :
    x < wienRoot n hn ∧ wienRoot n hn < y := by
  have hl : 0 < peakSlope n x := by
    rw [← mul_pos_iff_of_pos_right (Real.exp_pos x), scaled_slope, sub_pos]
    exact left.trans_le (mul_le_mul_of_nonneg_left (exp_below hx) (sub_nonneg.mpr ha))
  have hr : peakSlope n y < 0 := by
    rw [← mul_lt_mul_iff_left₀ (Real.exp_pos y), scaled_slope, zero_mul, sub_neg]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_above hy hu) (sub_nonneg.mpr hb)) right
  constructor
  · rcases lt_trichotomy x (wienRoot n hn) with h | h | h
    · exact h
    · exact (hl.ne' ((wienRoot_unique hn hx).mpr h)).elim
    · exact (hl.asymm (peakSlope_neg hn h)).elim
  · rcases lt_trichotomy y (wienRoot n hn) with h | h | h
    · exact (hr.asymm (peakSlope_pos hn hy h)).elim
    · exact (hr.ne ((wienRoot_unique hn hy).mpr h)).elim
    · exact h

theorem frequency_root_bounds :
    2.82143 < wienRoot 3 (by decide) ∧ wienRoot 3 (by decide) < 2.82144 := by
  apply enclose_root <;> norm_num [upperBase, lowerBase, Finset.sum_range_succ, Nat.factorial]

theorem wavelength_root_bounds :
    4.96511 < wienRoot 5 (by decide) ∧ wienRoot 5 (by decide) < 4.96512 := by
  apply enclose_root <;> norm_num [upperBase, lowerBase, Finset.sum_range_succ, Nat.factorial]

end QM.Planck
