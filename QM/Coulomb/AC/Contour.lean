module

public import QM.Coulomb.AC.Rectangle
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A uniform integral estimate along the real edge
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Complex Set

/-- The two zeros remove the inverse-distance bounds on the vertical sides. -/
def weighted (g : ℂ → ℂ) (z : ℂ) : ℂ := (z - 1) * (9/8 - z) * g z

theorem weighted_differentiable {g : ℂ → ℂ} {s : ℂ} (h : DifferentiableAt ℂ g s) :
    DifferentiableAt ℂ (weighted g) s :=
  (((differentiableAt_id.sub_const _).mul (differentiableAt_id.const_sub _))).mul h

private theorem weighted_estimate {g : ℂ → ℂ} {C : ℝ} {s : ℂ}
    (hs : s ∈ box) (h : (-s.im) * ‖g s‖ ≤ C)
    (hedge : s.re = 1 ∨ s.re = 9/8 ∨ s.im = -(1/8)) :
    ‖weighted g s‖ ≤ C := by
  have hprod : ‖s - 1‖ * ‖(9/8 : ℂ) - s‖ ≤ -s.im := by
    rcases hedge with hl | hr | hb
    · have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
      rw [sub_re, one_re, hl, sub_self, abs_zero, zero_add, sub_im, one_im, sub_zero,
        abs_of_nonpos (box_im hs)] at h1
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((box_other_dist hs).trans (by norm_num))).trans h1
    · have h2 := Complex.norm_le_abs_re_add_abs_im ((9/8 : ℂ) - s)
      rw [show (9/8 : ℂ) = (((9/8 : ℝ)) : ℂ) by norm_num, sub_re, ofReal_re,
        hr, sub_self, abs_zero, zero_add, sub_im, ofReal_im, zero_sub,
        abs_of_nonneg (neg_nonneg.mpr (box_im hs))] at h2
      norm_num at h2
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((box_dist hs).trans (by norm_num))).trans h2
    · rw [hb]
      exact (mul_le_mul (box_dist hs) (box_other_dist hs) (norm_nonneg _) (by norm_num)).trans
        (by norm_num)
  rw [weighted, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans h

private theorem coord_mem {a b : ℝ} (ha : a ∈ Icc (1:ℝ) (9/8))
    (hb : b ∈ Icc (-(1/8):ℝ) 0) : (a : ℂ) + b * I ∈ box := by
  simpa [box_mem, and_assoc] using And.intro ha hb

/-- Cauchy's theorem transfers an estimate on the lower and vertical sides
to an averaged estimate on the upper side. The bound is independent of any
regularization parameter contained in g. -/
theorem contour_bound {g : ℂ → ℂ} {C : ℝ}
    (hd : ∀ s ∈ box, DifferentiableAt ℂ g s)
    (h : ∀ s ∈ box, (-s.im) * ‖g s‖ ≤ C) :
    ‖∫ r : ℝ in (1:ℝ)..(9/8), weighted g r‖ ≤ 3/8 * C := by
  have hr : (1:ℝ) ≤ 9/8 := by norm_num
  have hi : (-(1/8):ℝ) ≤ 0 := by norm_num
  have heq := integral_boundary_rect_eq_zero_of_differentiableOn
    (weighted g) ⟨1,-(1/8)⟩ ⟨9/8,0⟩ (by
      dsimp only
      rw [uIcc_of_le hr, uIcc_of_le hi]
      exact fun s hs => (weighted_differentiable (hd s hs)).differentiableWithinAt)
  simp only [ofReal_zero, zero_mul, add_zero] at heq
  have bot : ‖∫ r : ℝ in (1:ℝ)..(9/8),
      weighted g (r + ((-(1/8):ℝ) : ℂ) * I)‖ ≤ C * |(9/8:ℝ) - 1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hmem
    rw [uIoc_of_le hr] at hmem
    have hs := coord_mem (Ioc_subset_Icc_self hmem) (left_mem_Icc.mpr hi)
    exact weighted_estimate hs (h _ hs) (Or.inr (Or.inr (by simp)))
  have vert (a : ℝ) (ha : a = 1 ∨ a = 9/8) :
      ‖I • ∫ t : ℝ in (-(1/8):ℝ)..0, weighted g (a + t * I)‖ ≤ C * |(0:ℝ) - -(1/8)| := by
    rw [norm_smul, norm_I, one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t hmem
    rw [uIoc_of_le hi] at hmem
    have ha' : a ∈ Icc (1:ℝ) (9/8) := by rcases ha with rfl | rfl <;> norm_num
    have hs := coord_mem ha' (Ioc_subset_Icc_self hmem)
    apply weighted_estimate hs (h _ hs)
    simpa using ha.imp_right (fun hb => Or.inl hb :
      a = 9/8 → a = 9/8 ∨ t = -(1/8))
  have tri (a b c d : ℂ) (he : a - b + c - d = 0) :
      ‖b‖ ≤ ‖a‖ + ‖c‖ + ‖d‖ := by
    have hb : b = a + c - d := by linear_combination -he
    rw [hb]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply (tri _ _ _ _ heq).trans
  apply (add_le_add (add_le_add bot (vert _ (Or.inr rfl))) (vert _ (Or.inl rfl))).trans
  norm_num
  linarith

end QM.Coulomb.AC
