module

public import QM.Spectral.Periodic

/-!
# Time autocorrelation as a Fourier integral of the energy law
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open WOTSpectralMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem phase_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun E => phase h E t) μ := by
  apply Integrable.of_bound (by unfold phase; fun_prop) 1
  exact Eventually.of_forall fun E => (phase_norm h E t).le

theorem return_distance (x : H) (t : ℝ) (z : ℂ) :
    ‖z • x - evolve T sa h t x‖ ^ 2 =
      ∫ E, ‖z - phase h E t‖ ^ 2 ∂(resolution T sa).diagonalMeasure x := by
  let f := expFunction (scale h * t)
  let g := fun _ : ℝ => z
  have hm : Measurable (g - f) := measurable_const.sub (expFunction_measurable _)
  have hb : ∃ C, ∀ E, ‖(g - f) E‖ ≤ C := by
    refine ⟨‖z‖ + 1,fun E => ?_⟩
    exact (norm_sub_le _ _).trans_eq (congrArg (‖z‖ + ·) (expFunction_modulus _ E))
  have hx := boundedIntegral_norm_sq_eq_integral (resolution T sa) hm hb x
  rw [boundedIntegral_sub _ (measurable_const (a := z)) (expFunction_measurable _)
    ⟨‖z‖,fun _ => le_rfl⟩ (expFunction_bounded _), boundedIntegral_const] at hx
  simp_rw [phase_expFunction]
  exact hx

theorem rotated_autocorrelation (x : H) (t : ℝ) (z : ℂ) :
    (conj z * ⟪x, evolve T sa h t x⟫_ℂ).re =
      (conj z * ∫ E, phase h E t ∂(resolution T sa).diagonalMeasure x).re := by
  let μ := (resolution T sa).diagonalMeasure x
  have hi : Integrable (fun E => conj z * phase h E t) μ :=
    (phase_integrable h μ t).const_mul _
  have he : (∫ E, ‖z - phase h E t‖ ^ 2 ∂μ) =
      ‖x‖ ^ 2 * ‖z‖ ^ 2 - 2 * (conj z * ∫ E, phase h E t ∂μ).re + ‖x‖ ^ 2 := by
    have hm : μ.real Set.univ = ‖x‖ ^ 2 := by
      rw [Measure.real_def, show μ Set.univ = _ from diagonalMeasure_univ _ _,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    have hsub : Integrable (fun E => ‖z‖ ^ 2 - 2 * RCLike.re (conj z * phase h E t)) μ :=
      (integrable_const _).sub (hi.re.const_mul 2)
    simp_rw [norm_sub_sq (𝕜 := ℂ), RCLike.inner_apply, mul_comm (phase h _ t) (conj z),
      phase_norm, one_pow]
    rw [integral_add hsub (integrable_const 1),
      integral_sub (integrable_const _) (hi.re.const_mul 2), integral_const_mul, integral_re hi,
      integral_const_mul, integral_const, integral_const, hm, smul_eq_mul, smul_eq_mul, mul_one]
    rfl
  have hd := (return_distance T sa h x t z).trans he
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, norm_smul, norm_evolve, mul_pow] at hd
  simp only [RCLike.re_eq_complex_re] at hd
  unfold μ at hd
  linarith

theorem autocorrelation (x : H) (t : ℝ) :
    ⟪x,evolve T sa h t x⟫_ℂ = ∫ E, phase h E t ∂(resolution T sa).diagonalMeasure x := by
  apply Complex.ext
  · simpa using rotated_autocorrelation T sa h x t 1
  · simpa [Complex.mul_re] using rotated_autocorrelation T sa h x t Complex.I

end QM.Spectral
