module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Plancherel for the integral Fourier transform

The integral transform and the unitary extension to L² have different types.
For integrable, square-integrable functions, identify the representatives
almost everywhere by testing against compactly supported smooth functions.
This supplies the premise of Physlib's harmonic oscillator completeness theorem.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real SchwartzMap
open scoped FourierTransform ContDiff

namespace QM.Wave

variable {f : ℝ → ℂ}

private theorem test_ext {u : Lp ℂ 2 (volume : Measure ℝ)} {v : ℝ → ℂ}
    (hc : Continuous v) (hpair : ∀ g : 𝓢(ℝ, ℂ),
      Lp.toTemperedDistribution u g = ∫ x, g x • v x) :
    ⇑u =ᵐ[volume] v := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using hpair (hs'.toSchwartzMap hg')

/-- On L¹ ∩ L² the L² Fourier transform agrees almost everywhere with the
ordinary integral Fourier transform. -/
theorem fourier_integral_ae (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁
  refine test_ext hc fun g => ?_
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, 𝓕 g x • f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        continuous_fourierChar continuous_inner g.integrable h₁

/-- The inverse transform has the same compatibility on L¹ ∩ L². -/
theorem fourierInv_integral_ae (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕⁻ (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner.neg h₁
  refine test_ext hc fun g => ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, 𝓕⁻ g x • f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by
      have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
        change -(innerₗ ℝ).flip = -innerₗ ℝ
        rw [flip_innerₗ]
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
        (μ := volume) (ν := volume) continuous_fourierChar continuous_inner.neg g.integrable h₁
      rw [hflip] at h
      simpa only [SchwartzMap.fourierInv_coe] using! h

/-- Plancherel's identity with the eLpNorm of functions on both sides. -/
theorem plancherel (h₁ : Integrable f) (h₂ : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (fourier_integral_ae h₁ h₂),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (𝓕 (h₂.toLp f))),
    ← Lp.norm_def, Lp.norm_fourier_eq, Lp.norm_toLp,
    ENNReal.ofReal_toReal h₂.eLpNorm_ne_top]

end QM.Wave
