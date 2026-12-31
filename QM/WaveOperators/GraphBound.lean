module

public import QM.WaveOperators.Free
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform bound on the domain of the three-dimensional free Hamiltonian

The Fourier profile factors into a square-integrable resolvent weight
and the transform of a shifted kinetic operator. Cauchy–Schwarz and the
inverse integral then give a bounded continuous representative for
every state in the kinetic domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace
open scoped FourierTransform InnerProductSpace

namespace QM.WaveOperators

/-- A three-dimensional frequency weight. Its square is integrable at
infinity because the decay exponent four exceeds the dimension. -/
def weight (ξ : Space 3) : ℝ := (1 + ‖ξ‖ ^ 2)⁻¹

theorem weight_pos (ξ : Space 3) : 0 < weight ξ := by unfold weight; positivity

theorem weight_mem : MemLp weight 2 volume := by
  have hc : Continuous weight := by
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun ξ => by
      change (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0
      positivity)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Space 3) (μ := volume)
    (r := 4) (by rw [Space.finrank_eq_dim]; norm_num)
  refine hi.congr (Eventually.of_forall fun ξ => ?_)
  change (1 + ‖ξ‖ ^ 2) ^ (-(4 : ℝ) / 2) = weight ξ ^ 2
  rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_two, weight, inv_pow]

/-- The constant depends only on the dimension and Fourier convention. -/
def embedConst : ℝ := ‖weight_mem.toLp weight‖

theorem embedConst_nonneg : 0 ≤ embedConst := norm_nonneg _

private theorem integral_weight_le (q : SpaceDHilbertSpace 3) :
    (∫ ξ, weight ξ * ‖q ξ‖) ≤ embedConst * ‖q‖ := by
  let v := weight_mem.toLp weight
  let w := (Lp.memLp q).norm.toLp _
  have he : (∫ ξ, weight ξ * ‖q ξ‖) = ⟪v, w⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weight_mem.coeFn_toLp, (Lp.memLp q).norm.coeFn_toLp] with ξ hv hw
    simp only [Real.inner_apply, v, w, hv, hw, mul_comm]
  have hn : ‖w‖ = ‖q‖ := by
    rw [show w = (Lp.memLp q).norm.toLp _ from rfl, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable q), Lp.norm_def]
  rw [he, ← hn]
  exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) v w)

namespace Particle

variable (P : Particle)

/-- The transform of `(1 + K/scale)u`, where `K` is the free Hamiltonian. -/
def graphProfile (u : (P.free 3).domain) : SpaceDHilbertSpace 3 :=
  fourierUnitary 3 ((u : SpaceDHilbertSpace 3) + ((P.scale : ℂ)⁻¹) • P.free 3 u)

theorem graphProfile_bound (u : (P.free 3).domain) :
    ‖P.graphProfile u‖ ≤ ‖(u : SpaceDHilbertSpace 3)‖ + P.scale⁻¹ * ‖P.free 3 u‖ := by
  rw [graphProfile, LinearIsometryEquiv.norm_map]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg P.scale_pos.le]

theorem graphProfile_ae (u : (P.free 3).domain) :
    ∀ᵐ ξ ∂volume, P.graphProfile u ξ =
      ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * fourierUnitary 3 (u : SpaceDHilbertSpace 3) ξ := by
  rw [graphProfile, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (fourierUnitary 3 (u : SpaceDHilbertSpace 3))
    ((P.scale : ℂ)⁻¹ • fourierUnitary 3 (P.free 3 u)),
    Lp.coeFn_smul ((P.scale : ℂ)⁻¹) (fourierUnitary 3 (P.free 3 u)), P.fourier_free u]
      with ξ h₁ h₂ h₃
  simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, energy,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hn := Complex.ofReal_ne_zero.mpr P.scale_pos.ne'
  field_simp

theorem weighted_profile (u : (P.free 3).domain) :
    (fun ξ => weight ξ * ‖P.graphProfile u ξ‖) =ᵐ[volume]
      fun ξ => ‖fourierUnitary 3 (u : SpaceDHilbertSpace 3) ξ‖ := by
  filter_upwards [P.graphProfile_ae u] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), weight,
    inv_mul_cancel_left₀ (by positivity)]

theorem fourier_integrable (u : (P.free 3).domain) :
    Integrable (fourierUnitary 3 (u : SpaceDHilbertSpace 3) : Space 3 → ℂ) := by
  apply (integrable_norm_iff (Lp.aestronglyMeasurable _)).mp
  exact (weight_mem.integrable_mul (Lp.memLp (P.graphProfile u)).norm).congr
    (P.weighted_profile u)

theorem fourier_norm_integral_le (u : (P.free 3).domain) :
    (∫ ξ, ‖fourierUnitary 3 (u : SpaceDHilbertSpace 3) ξ‖) ≤
      embedConst * (‖(u : SpaceDHilbertSpace 3)‖ + P.scale⁻¹ * ‖P.free 3 u‖) := by
  rw [← integral_congr_ae (P.weighted_profile u)]
  exact (integral_weight_le _).trans
    (mul_le_mul_of_nonneg_left (P.graphProfile_bound u) embedConst_nonneg)

/-- Sobolev embedding on the exact kinetic domain with explicit mass
and action dependence. This is an a.e. statement about `L²` classes. -/
theorem kinetic_bound (u : (P.free 3).domain) :
    ∀ᵐ x ∂volume, ‖(u : SpaceDHilbertSpace 3) x‖ ≤
      embedConst * (‖(u : SpaceDHilbertSpace 3)‖ + P.scale⁻¹ * ‖P.free 3 u‖) := by
  have he := inverse_ae (P.fourier_integrable u)
    (fourierUnitary 3 (u : SpaceDHilbertSpace 3)) (EventuallyEq.refl _ _)
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  filter_upwards [he] with x hx
  rw [hx]
  exact (inverse_norm_le _ _).trans (P.fourier_norm_integral_le u)

end Particle
end QM.WaveOperators
