module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Product limit for a differentiable short step

At the unit of a real Banach algebra the local inverse of the
exponential exists, with derivative the identity. This gives
operator-norm convergence without requiring a contractive step,
a diagonalization or a preferred logarithm away from the unit.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology

theorem product_limit {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {F : ℝ → E} {D : E} (h₀ : F 0 = 1) (hd : HasDerivAt F D 0) :
    Tendsto (fun n : ℕ => (F (n : ℝ)⁻¹)^n) atTop (𝓝 (exp D)) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ _
  let I := ContinuousLinearEquiv.refl ℝ E
  have he : HasStrictFDerivAt exp (I : E →L[ℝ] E) 0 := hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp I 0
  have hL : HasFDerivAt L (I : E →L[ℝ] E) (F 0) := by
    rw [h₀, ← exp_zero]
    exact he.to_localInverse.hasFDerivAt
  have hL₀ : L (F 0) = 0 := by rw [h₀, ← exp_zero]; exact he.localInverse_apply_image
  have hd' : HasDerivAt (L ∘ F) D 0 := hL.comp_hasDerivAt _ hd
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => n • L (F (n : ℝ)⁻¹)) atTop (𝓝 D) := by
    simpa only [Function.comp_def, zero_add, hL₀, sub_zero, inv_inv, Nat.cast_smul_eq_nsmul]
      using hd'.tendsto_slope_zero_right.comp hn
  have hs : Tendsto (fun n : ℕ => F (n : ℝ)⁻¹) atTop (𝓝 (exp (0:E))) := by
    rw [exp_zero, ← h₀]
    exact hd.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop)
  refine hpow.exp.congr' ?_
  filter_upwards [hs.eventually he.eventually_right_inverse] with n hn
  exact (exp_nsmul n _).trans (congrArg (fun x : E => x^n) hn)

end QM.Lindblad
end
