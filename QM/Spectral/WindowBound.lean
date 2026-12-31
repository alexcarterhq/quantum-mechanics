module

public import QM.Spectral.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding a spectral window from a shifted resolvent equation

The source y need not lie in the operator domain. Its energy-selected
part lies there and can be tested against the solution of the equation.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) {r E δ : ℝ}

/-- The selected component is bounded by twice the imaginary shift
times the norm of the (unscaled) response. -/
theorem window_norm_bound (hr : 1 ≤ r) (hd : 0 ≤ δ) (y : H) (v : T.domain)
    (he : T v - (E : ℂ) • (v : H) =
      (r : ℂ) • y + ((r : ℂ) * δ * Complex.I) • (v : H)) :
    ‖event T sa (Metric.ball E δ) y‖ ≤ 2 * δ * ‖(v : H)‖ := by
  let P := event T sa (Metric.ball E δ)
  obtain ⟨hw, hb⟩ := residual_ball T sa y E δ hd
  let w : T.domain := ⟨P y,hw⟩
  have hpos := zero_lt_one.trans_le hr
  have hid : ⟪(r : ℂ) • y, P y⟫_ℂ =
      ⟪(v : H),T w - (E : ℂ) • P y⟫_ℂ -
        ⟪((r : ℂ) * δ * Complex.I) • (v : H),P y⟫_ℂ := by
    rw [← sub_eq_iff_eq_add.mpr he, inner_sub_left, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, inner_sub_right, inner_smul_right]
    exact congrArg (fun z : ℂ =>
      z - E * ⟪(v : H),P y⟫_ℂ - ⟪((r : ℂ) * δ * Complex.I) • (v : H),P y⟫_ℂ)
      (LinearPMap.IsSelfAdjoint.isSymmetric sa v w)
  have hnorm : ‖⟪(r : ℂ) • y,P y⟫_ℂ‖ = r * ‖P y‖ ^ 2 := by
    rw [inner_smul_left, Complex.conj_ofReal,
      Projective.expectation (event_projection T sa _) y, Projective.weight, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hest := (norm_sub_le ⟪(v : H),T w - (E : ℂ) • P y⟫_ℂ
    ⟪((r : ℂ) * δ * Complex.I) • (v : H),P y⟫_ℂ).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [← hid, hnorm, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg hd, Complex.norm_I,
    mul_one] at hest
  change ‖T w - (E : ℂ) • P y‖ ≤ δ * ‖P y‖ at hb
  change ‖P y‖ ≤ _
  by_cases hw0 : P y = 0
  · rw [hw0,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (mul_pos hpos (norm_pos_iff.mpr hw0))
  have h₁ := mul_le_mul_of_nonneg_left hb (norm_nonneg (v : H))
  have h₂ := mul_le_mul_of_nonneg_right hr (show 0 ≤ δ * ‖(v : H)‖ * ‖P y‖ by positivity)
  linarith

end QM.Spectral
