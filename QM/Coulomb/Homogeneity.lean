module

public import QM.Coulomb.Packets
public import QM.Coulomb.Dilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Different scaling laws for kinetic and Coulomb potential energy

The kinetic term scales quadratically under spatial dilation. The potential
term scales linearly. Both identities are equalities of vectors in L²,
including at the potential singularity in the almost-everywhere sense.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Constants
open scoped SchwartzMap FourierTransform InnerProductSpace

variable {d : ℕ} {s : ℝ}

def rescale (hs : 0 < s) (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ (Space d) s hs.ne').toContinuousLinearEquiv f

theorem rescale_apply (hs : 0 < s) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    rescale hs f x = f (s • x) := rfl

theorem dilation_schwartz (hs : 0 < s) (f : 𝓢(Space d, ℂ)) :
    dilation s (schwartzIncl volume f) = schwartzIncl volume (rescale hs f) := by
  apply Lp.ext
  exact (dilation_schwartz_ae hs f).trans
    (SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (rescale hs f)).symm

theorem fourier_rescale (hs : 0 < s) (f : 𝓢(Space d, ℂ)) (p : Space d) :
    𝓕 (rescale hs f) p =
      (s ^ Module.finrank ℝ (Space d))⁻¹ • 𝓕 f (s⁻¹ • p) := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Space d => Real.fourierChar (-⟪x, s⁻¹ • p⟫_ℝ) • f x) s (hR := hs.le)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans he
  rw [rescale_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

variable (Q : SpaceDQuantumSystem d)

theorem kineticValue_scale (s : ℝ) (p : Space d) :
    kineticValue Q (s • p) = s ^ 2 * kineticValue Q p := by
  unfold kineticValue
  rw [mul_left_comm]
  apply congrArg ((2 * Q.m)⁻¹ * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [momentumValue, momentumValue, real_inner_smul_left]
  ring

theorem kinetic_dilation (hs : 0 < s) (f : 𝓢(Space d, ℂ)) :
    Q.kineticOperator ⟨_, schwartz_kinetic Q (rescale hs f)⟩ =
      ((s : ℂ) ^ 2) • dilation s (Q.kineticOperator ⟨_, schwartz_kinetic Q f⟩) := by
  obtain ⟨u, hu, hu'⟩ := kinetic_symbol Q f
  obtain ⟨v, hv, hv'⟩ := kinetic_symbol Q (rescale hs f)
  rw [hu, hv, dilation_schwartz, ← map_smul]
  apply congrArg (schwartzIncl volume)
  suffices hh : 𝓕 v = 𝓕 (((s : ℂ) ^ 2) • rescale hs u) by
    simpa using congrArg (fun g : 𝓢(Space d, ℂ) => 𝓕⁻ g) hh
  ext p
  rw [hv', fourier_rescale, FourierTransform.fourier_smul, _root_.smul_apply,
    fourier_rescale, hu', kineticValue_scale, Complex.real_smul, Complex.real_smul,
    smul_eq_mul]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp

variable (H : HydrogenAtom 3)

theorem potential_scale (hs : 0 < s) (x : Space 3) :
    H.potential x = s * H.potential (s • x) := by
  simp only [HydrogenAtom.potential_eq]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_inv,
    mul_left_comm s, ← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul]

theorem potential_dilation (hs : 0 < s) (u : H.potentialOperator.domain)
    (hu : dilation s (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain) :
    H.potentialOperator ⟨_, hu⟩ = (s : ℂ) • dilation s (H.potentialOperator u) := by
  apply Lp.ext
  filter_upwards [PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H ⟨_, hu⟩,
    Lp.coeFn_smul (s : ℂ) (dilation s (H.potentialOperator u)),
    dilation_ae hs (H.potentialOperator u), dilation_ae hs (u : SpaceDHilbertSpace 3),
    (Measure.quasiMeasurePreserving_smul volume hs.ne').ae_eq_comp
      (PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H u)] with x h₁ h₂ h₃ h₄ h₅
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change (H.potential x : ℂ) * dilation s (u : SpaceDHilbertSpace 3) x =
    (s : ℂ) * dilation s (H.potentialOperator u) x
  change H.potentialOperator u (s • x) =
    (H.potential (s • x) : ℂ) * (u : SpaceDHilbertSpace 3) (s • x) at h₅
  rw [h₄, h₃, h₅, potential_scale H hs x, Complex.ofReal_mul, mul_assoc]

end QM.Coulomb
