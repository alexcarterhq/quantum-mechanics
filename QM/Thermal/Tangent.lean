module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative tangent inequality

Eigenvalues of a density matrix lie in [0,1]. On this interval the
function x log x has curvature at least one. The proof differentiates
in the point of tangency y and treats the endpoint x = 0 separately.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

private def remainder (x y : ℝ) : ℝ :=
  x * (Real.log x - Real.log y) - x + y - (x - y) ^ 2 / 2

private theorem remainder_deriv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (remainder x) ((y - x) * (1 - y) / y) y := by
  have h₁ := ((Real.hasDerivAt_log hy.ne').const_sub (Real.log x)).const_mul x
  have h₂ := ((hasDerivAt_id' y).const_sub x).pow 2
  convert ((h₁.sub_const x).add (hasDerivAt_id' y)).sub (h₂.div_const 2) using 1
  · rfl
  · field_simp
    ring

theorem entropy_tangent {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    (x - y) ^ 2 / 2 ≤ x * (Real.log x - Real.log y) - x + y := by
  rcases hx.1.eq_or_lt with he | hpos
  · rw [← he, zero_mul, sub_zero]
    nlinarith [hy.1, hy.2]
  have he : remainder x x = 0 := by simp [remainder]
  apply sub_nonneg.mp
  change 0 ≤ remainder x y
  rcases le_total x y with hxy | hyx
  · have hm : MonotoneOn (remainder x) (Set.Icc x y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) _
        (f' := fun z => (z - x) * (1 - z) / z)
      · intro z hz
        exact (remainder_deriv x (hpos.trans_le (interior_subset hz).1)).hasDerivWithinAt
      · intro z hz
        have h : z ∈ Set.Icc x y := interior_subset hz
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.1)
          (sub_nonneg.mpr (h.2.trans hy.2))) (hx.1.trans h.1)
      · intro z hz
        exact (remainder_deriv x (hpos.trans_le hz.1)).continuousAt.continuousWithinAt
    rw [← he]
    exact hm (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  · have hm : AntitoneOn (remainder x) (Set.Icc y x) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y x) _
        (f' := fun z => (z - x) * (1 - z) / z)
      · intro z hz
        exact (remainder_deriv x (hy.1.trans_le (interior_subset hz).1)).hasDerivWithinAt
      · intro z hz
        have h : z ∈ Set.Icc y x := interior_subset hz
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr h.2) (sub_nonneg.mpr (h.2.trans hx.2))) (hy.1.le.trans h.1)
      · intro z hz
        exact (remainder_deriv x (hy.1.trans_le hz.1)).continuousAt.continuousWithinAt
    rw [← he]
    exact hm (Set.left_mem_Icc.mpr hyx) (Set.right_mem_Icc.mpr hyx) hyx

end QM.Thermal
end
