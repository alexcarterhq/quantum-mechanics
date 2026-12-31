module

public import QM.Spectral.Correlation
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Autocorrelation decay for an absolutely continuous energy distribution
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open scoped Real FourierTransform

variable (h : Hbar)

/-- Convert physical time to the frequency parameter for the cyclic Fourier transform. -/
def phaseScale : ℝ := (2 * π * h.val)⁻¹

theorem phaseScale_pos : 0 < phaseScale h :=
  inv_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) h.2)

theorem phase_fourierChar (E t : ℝ) :
    phase h E t = (Real.fourierChar (-(E * (t * phaseScale h))) : ℂ) := by
  rw [phase, Real.fourierChar_apply, phaseScale]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh : (h.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.ne'
  congr 1
  push_cast
  field_simp

/-- A Radon–Nikodym density for the energy law makes the autocorrelation
the ordinary Fourier transform evaluated at t/(2πℏ). -/
theorem phase_integral_fourier {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : μ ≪ (volume : Measure ℝ)) (t : ℝ) :
    (∫ E, phase h E t ∂μ) =
      𝓕 (fun E => ((μ.rnDeriv volume E).toReal : ℂ)) (t * phaseScale h) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume ha]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ _)
    (Measure.rnDeriv_lt_top μ _), Real.fourier_real_eq]
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  dsimp only
  rw [phase_fourierChar, Complex.real_smul, Circle.smul_def, smul_eq_mul, mul_comm]

theorem phase_integral_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : μ ≪ (volume : Measure ℝ)) :
    Tendsto (fun t => ∫ E, phase h E t ∂μ) (cocompact ℝ) (𝓝 0) := by
  have hf : Tendsto (fun t => t * phaseScale h) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulRight₀ _ (phaseScale_pos h).ne').map_cocompact.le
  simp_rw [phase_integral_fourier h ha]
  exact (Real.zero_at_infty_fourier _).comp hf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem autocorrelation_decay (x : H) (ha : (resolution T sa).diagonalMeasure x ≪ volume) :
    Tendsto (fun t => ⟪x,evolve T sa h t x⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  simp_rw [autocorrelation]
  exact phase_integral_decay h ha

end QM.Spectral
