module

public import QM.Planck.Radiation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The dimensionless peak equation

For n > 1, the shape xⁿ/(exp x − 1) has a unique global maximum on x > 0.
Its derivative changes sign at the positive solution of n(1 − exp(−x)) = x.
The solution lies strictly between n − 1 and n.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Real Set

variable {n : ℕ} {x : ℝ}

/-- The sign of the normalized spectrum's derivative at x > 0. -/
def peakSlope (n : ℕ) (x : ℝ) : ℝ := n * (1 - Real.exp (-x)) - x

theorem peakSlope_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (peakSlope n) (n / Real.exp x - 1) x := by
  have hi := hasDerivAt_id' x
  refine ((((hi.neg.exp).const_sub 1).const_mul (n : ℝ)).sub hi).congr_deriv ?_
  rw [Pi.neg_apply, Real.exp_neg]
  ring

theorem peakSlope_pos_left (hx : 0 < x) (h : x ≤ (n : ℝ) - 1) :
    0 < peakSlope n x := by
  have he : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hn : 0 < (n : ℝ) := by linarith
  have h₂ := (one_div_lt_one_div_of_lt (by positivity : 0 < x + 1) he)
  rw [peakSlope, Real.exp_neg, sub_pos]
  calc
    x = (x + 1) * (1 - 1 / (x + 1)) := by field_simp; ring
    _ ≤ (n : ℝ) * (1 - 1 / (x + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
    _ < (n : ℝ) * (1 - (Real.exp x)⁻¹) := by
      rw [one_div] at h₂
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left h₂ 1) hn

theorem peakSlope_decreasing (hn : 1 < n) :
    StrictAntiOn (peakSlope n) (Ici ((n : ℝ) - 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun y _ => (peakSlope_deriv n y).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ici, mem_Ioi] at hy
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  rw [(peakSlope_deriv n y).deriv, sub_neg, div_lt_one (Real.exp_pos _)]
  exact lt_trans (by linarith : (n : ℝ) < y + 1) (Real.add_one_lt_exp (by linarith))

theorem peak_exists (hn : 1 < n) :
    ∃ x ∈ Ioo ((n : ℝ) - 1) (n : ℝ), peakSlope n x = 0 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlo := peakSlope_pos_left (show 0 < (n : ℝ) - 1 by linarith) le_rfl
  have hhi : peakSlope n n < 0 := by
    rw [peakSlope, sub_neg]
    exact mul_lt_of_lt_one_right (by linarith) (sub_lt_self _ (Real.exp_pos _))
  exact intermediate_value_Ioo' (by linarith : (n : ℝ) - 1 ≤ n)
    (fun y _ => (peakSlope_deriv n y).continuousAt.continuousWithinAt) ⟨hhi, hlo⟩

/-- Positive solution of the Wien equation. -/
def wienRoot (n : ℕ) (hn : 1 < n) : ℝ := (peak_exists hn).choose

theorem wienRoot_bounds (hn : 1 < n) :
    (n : ℝ) - 1 < wienRoot n hn ∧ wienRoot n hn < n :=
  (peak_exists hn).choose_spec.1

theorem wienRoot_pos (hn : 1 < n) : 0 < wienRoot n hn :=
  lt_trans (sub_pos.mpr (by exact_mod_cast hn)) (wienRoot_bounds hn).1

theorem wienRoot_spec (hn : 1 < n) : peakSlope n (wienRoot n hn) = 0 :=
  (peak_exists hn).choose_spec.2

/-- The equation used in Planck's §161 when n = 5. -/
theorem wienRoot_equation (hn : 1 < n) :
    Real.exp (-wienRoot n hn) + wienRoot n hn / n - 1 = 0 := by
  have h := wienRoot_spec hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have : 0 < (n : ℝ) := one_pos.trans hn'
  unfold peakSlope at h
  field_simp
  linarith

theorem peakSlope_pos (hn : 1 < n) (hx : 0 < x) (h : x < wienRoot n hn) :
    0 < peakSlope n x := by
  rcases le_total x ((n : ℝ) - 1) with h₁ | h₁
  · exact peakSlope_pos_left hx h₁
  · rw [← wienRoot_spec hn]
    exact peakSlope_decreasing hn h₁ (wienRoot_bounds hn).1.le h

theorem peakSlope_neg (hn : 1 < n) (h : wienRoot n hn < x) : peakSlope n x < 0 := by
  have hr := (wienRoot_bounds hn).1.le
  rw [← wienRoot_spec hn]
  exact peakSlope_decreasing hn hr (hr.trans h.le) h

theorem wienRoot_unique (hn : 1 < n) (hx : 0 < x) :
    peakSlope n x = 0 ↔ x = wienRoot n hn := by
  refine ⟨fun he => ?_, fun he => he.symm ▸ wienRoot_spec hn⟩
  rcases lt_trichotomy x (wienRoot n hn) with h | h | h
  · exact ((peakSlope_pos hn hx h).ne' he).elim
  · exact h
  · exact ((peakSlope_neg hn h).ne he).elim

/-- Shape after the physical scale factors have been removed. -/
def spectralShape (n : ℕ) (x : ℝ) : ℝ := x ^ n / (Real.exp x - 1)

theorem spectralShape_deriv (hn : 1 < n) (hx : 0 < x) :
    HasDerivAt (spectralShape n)
      (x ^ (n - 1) * Real.exp x * peakSlope n x / (Real.exp x - 1) ^ 2) x := by
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hd := ((hasDerivAt_id' x).pow n).div ((Real.hasDerivAt_exp x).sub_const 1) he.ne'
  refine hd.congr_deriv ?_
  have hn' : x ^ n = x ^ (n - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [Pi.pow_apply, hn', peakSlope, Real.exp_neg]
  have hp := Real.exp_pos x
  field_simp

theorem spectralShape_increasing (hn : 1 < n) :
    StrictMonoOn (spectralShape n) (Ioc 0 (wienRoot n hn)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ hx => (spectralShape_deriv hn hx.1).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ioc, mem_Ioo] at hy
  rw [(spectralShape_deriv hn hy.1).deriv]
  exact div_pos (mul_pos (mul_pos (pow_pos hy.1 _) (Real.exp_pos _))
    (peakSlope_pos hn hy.1 hy.2)) (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy.1)) _)

theorem spectralShape_decreasing (hn : 1 < n) :
    StrictAntiOn (spectralShape n) (Ici (wienRoot n hn)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun _ hx =>
      (spectralShape_deriv hn ((wienRoot_pos hn).trans_le hx)).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ici, mem_Ioi] at hy
  have hp := (wienRoot_pos hn).trans hy
  rw [(spectralShape_deriv hn hp).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (pow_pos hp _) (Real.exp_pos _)) (peakSlope_neg hn hy))
    (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)) _)

theorem spectralShape_peak (hn : 1 < n) (hx : 0 < x) (hne : x ≠ wienRoot n hn) :
    spectralShape n x < spectralShape n (wienRoot n hn) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact spectralShape_increasing hn ⟨hx, h.le⟩ ⟨wienRoot_pos hn, le_rfl⟩ h
  · exact spectralShape_decreasing hn le_rfl h.le h

end QM.Planck
