module

public import QM.Coulomb.AC.Pencil

/-!
# A fixed rectangle of complex dilations
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Complex Set

/-- The upper edge consists of positive scales, approaching one from above. -/
def box : Set ℂ := Icc (1 : ℝ) (9/8) ×ℂ Icc (-(1/8) : ℝ) 0

theorem box_mem (s : ℂ) :
    s ∈ box ↔ (1 ≤ s.re ∧ s.re ≤ 9/8) ∧ (-(1/8) ≤ s.im ∧ s.im ≤ 0) := Iff.rfl

theorem box_one : (1 : ℂ) ∈ box := by norm_num [box_mem]

theorem box_real {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (9/8)) : (r : ℂ) ∈ box := by
  simpa [box_mem, and_assoc] using hr

theorem box_convex : Convex ℝ box := by
  intro x hx y hy a b ha hb hab
  rw [box_mem] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor
  · exact convex_Icc (1 : ℝ) (9/8) (show x.re ∈ Icc _ _ from hx.1)
      (show y.re ∈ Icc _ _ from hy.1) ha hb hab
  · exact convex_Icc (-(1/8) : ℝ) 0 (show x.im ∈ Icc _ _ from hx.2)
      (show y.im ∈ Icc _ _ from hy.2) ha hb hab

variable {s : ℂ}

theorem norm_ge_one (hs : s ∈ box) : 1 ≤ ‖s‖ :=
  (box_mem s |>.mp hs).1.1.trans (Complex.re_le_norm s)

theorem box_ne_zero (hs : s ∈ box) : s ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (norm_ge_one hs))

theorem box_im (hs : s ∈ box) : s.im ≤ 0 := ((box_mem s).mp hs).2.2

theorem box_dist (hs : s ∈ box) : ‖s - 1‖ ≤ 1/4 := by
  obtain ⟨⟨hl,hu⟩,⟨hb,ht⟩⟩ := (box_mem s).mp hs
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonpos ht]
  linarith

theorem box_norm (hs : s ∈ box) : ‖s‖ ≤ 2 := by
  have h := norm_le_norm_sub_add s 1
  rw [norm_one] at h
  linarith [box_dist hs]

theorem box_other_dist (hs : s ∈ box) : ‖(9/8 : ℂ) - s‖ ≤ 1/4 := by
  obtain ⟨⟨hl,hu⟩,⟨hb,ht⟩⟩ := (box_mem s).mp hs
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [show (9/8 : ℂ) = (((9/8 : ℝ)) : ℂ) by norm_num, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, abs_of_nonneg (sub_nonneg.mpr hu),
    abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

end QM.Coulomb.AC
