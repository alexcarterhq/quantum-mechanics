module

public import QM.WaveOperators.DollardJet
import Mathlib.Tactic.Linarith

/-!
# Growth of the momentum-space Laplacian

A quadratic majorant in the logarithmic parameter follows from three
fixed test derivatives. All norms are global Hilbert-space norms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace FourierTransform SchwartzMap ContDiff Laplacian

namespace QM.WaveOperators.Dollard.Test

local notation "H" => SpaceDHilbertSpace 3
variable (u : Test) (A : HydrogenAtom 3)

/-- The second derivative with the oscillatory phase removed. -/
def conjugated (r : ℝ) : H :=
  (modifier A).U (-r) (schwartzIncl volume (Δ (u.twist A r).schwartz))

theorem conjugated_ae (r : ℝ) :
    u.conjugated A r =ᵐ[volume] fun ξ =>
      phase ℏ (-r) (symbol A ξ) * (Δ (u.twist A r).schwartz) ξ := by
  rw [conjugated]
  refine (modifier_ae _ _ _).trans ?_
  filter_upwards [incl_ae (Δ (u.twist A r).schwartz)] with ξ hξ
  rw [hξ]

theorem conjugated_eq (r : ℝ) :
    u.conjugated A r = (1 - (r : ℂ) ^ 2) • u.conjugated A 0 +
      ((r : ℂ) * (r+1) / 2) • u.conjugated A 1 +
      ((r : ℂ) * (r-1) / 2) • u.conjugated A (-1) := by
  let x := (1 - (r : ℂ) ^ 2) • u.conjugated A 0
  let y := ((r : ℂ) * (r+1) / 2) • u.conjugated A 1
  let z := ((r : ℂ) * (r-1) / 2) • u.conjugated A (-1)
  apply Lp.ext
  filter_upwards [ae_nonzero, Lp.coeFn_add (x + y) z, Lp.coeFn_add x y,
    Lp.coeFn_smul (1 - (r : ℂ) ^ 2) (u.conjugated A 0),
    Lp.coeFn_smul ((r : ℂ) * (r+1) / 2) (u.conjugated A 1),
    Lp.coeFn_smul ((r : ℂ) * (r-1) / 2) (u.conjugated A (-1)),
    u.conjugated_ae A r, u.conjugated_ae A 0, u.conjugated_ae A 1, u.conjugated_ae A (-1)]
    with ξ hξ h₁ h₂ hx hy hz hr h₀ hp hn
  change u.conjugated A r ξ = (x + y + z : H) ξ
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply]
  unfold x y z
  rw [hx, hy, hz, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hr, h₀, hp, hn]
  exact u.laplacian_interpolation A r hξ

/-- Sum of three fixed derivative norms. -/
def laplaceBound : ℝ := ‖u.conjugated A 0‖ + ‖u.conjugated A 1‖ + ‖u.conjugated A (-1)‖

theorem laplaceBound_nonneg : 0 ≤ u.laplaceBound A := by
  unfold laplaceBound
  positivity

private theorem middle_bound (z : ℂ) (r : ℝ) (hz : ‖z‖ ≤ ‖(r : ℂ)‖ + ‖(1 : ℂ)‖) :
    ‖(r : ℂ) * z / 2‖ ≤ 1 + r ^ 2 := by
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|r| - 1), sq_abs r, sq_nonneg r]

theorem laplace_bound (r : ℝ) :
    ‖schwartzIncl volume (Δ (u.twist A r).schwartz)‖ ≤ (1 + r ^ 2) * u.laplaceBound A := by
  have h₀ : ‖1 - (r : ℂ) ^ 2‖ ≤ 1 + r ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp := middle_bound _ r (norm_add_le (r : ℂ) 1)
  have hn := middle_bound _ r (norm_sub_le (r : ℂ) 1)
  rw [← (modifier A).norm (-r), ← conjugated, u.conjugated_eq A r, laplaceBound,
    mul_add (1 + r ^ 2), mul_add (1 + r ^ 2)]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

end QM.WaveOperators.Dollard.Test
