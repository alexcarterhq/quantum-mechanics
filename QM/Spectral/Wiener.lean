module

public import QM.Spectral.PhaseMean

/-!
# Wiener's theorem for the time average of the return probability
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set

variable (h : Hbar) (μ : Measure ℝ) [IsFiniteMeasure μ]

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem phase_mixed (t : ℝ) :
    (∫ z : ℝ × ℝ, phase h (z.1-z.2) t ∂μ.prod ν) =
      (∫ E, phase h E t ∂μ) * conj (∫ F, phase h F t ∂ν) := by
  simp_rw [phase_sub_energy]
  rw [integral_prod_mul (fun E => phase h E t) (fun F => conj (phase h F t)),integral_conj]

theorem phase_average_mixed (T : ℝ) :
    (∫ z : ℝ × ℝ, phaseMean h T (z.1-z.2) ∂μ.prod ν) =
      ∫ u, (∫ E, phase h E (T*u) ∂μ) * conj (∫ F, phase h F (T*u) ∂ν) ∂window := by
  let f := fun z : ℝ × ℝ => fun u : ℝ => phase h (z.1-z.2) (T*u)
  have hi : Integrable (Function.uncurry f) ((μ.prod ν).prod window) := by
    have hf : Continuous (Function.uncurry f) := by
      unfold f Function.uncurry phase; fun_prop
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => (phase_norm h _ _).le
  unfold phaseMean
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun u => phase_mixed h μ ν _)

/-- The double energy integral is the modulus squared of the amplitude. -/
theorem phase_product (t : ℝ) :
    (∫ z : ℝ × ℝ, phase h (z.1-z.2) t ∂μ.prod μ) =
      ((‖∫ E, phase h E t ∂μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [phase_mixed,Complex.mul_conj',Complex.ofReal_pow]

theorem phase_average_product (T : ℝ) :
    (∫ z : ℝ × ℝ, phaseMean h T (z.1-z.2) ∂μ.prod μ) =
      (timeMean (fun t => ‖∫ E, phase h E t ∂μ‖ ^ 2) T : ℂ) := by
  unfold timeMean
  rw [phase_average_mixed,← integral_complex_ofReal]
  simp_rw [Complex.mul_conj',Complex.ofReal_pow]

/-- The diagonal mass is the probability that two independent
energy measurements on identically prepared copies agree. -/
def collision (μ : Measure ℝ) : ℝ := (μ.prod μ).real (diagonal ℝ)

theorem phase_average_law (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] :
    Tendsto (fun T => ∫ z : ℝ × ℝ, phaseMean h T (z.1-z.2) ∂ρ)
      (cocompact ℝ) (𝓝 (ρ.real (diagonal ℝ) : ℂ)) := by
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]; infer_instance
  have he : (ρ.real (diagonal ℝ) : ℂ) =
      ∫ z : ℝ × ℝ, (((diagonal ℝ).indicator (1 : ℝ × ℝ → ℝ) z : ℝ) : ℂ) ∂ρ := by
    rw [integral_complex_ofReal,integral_indicator_one measurableSet_diagonal]
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun T => (phaseMean_measurable h T).aestronglyMeasurable
  · exact Eventually.of_forall fun T => Eventually.of_forall fun z =>
      phaseMean_bound h T _
  · exact integrable_const _
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z.1 = z.2
  · rw [indicator_of_mem (show z ∈ diagonal ℝ from hz), Pi.one_apply,Complex.ofReal_one]
    simpa only [sub_eq_zero.mpr hz,ite_true] using phaseMean_limit h (z.1-z.2)
  rw [indicator_of_notMem (show z ∉ diagonal ℝ from hz),Complex.ofReal_zero]
  simpa only [ite_eq_right (sub_ne_zero.mpr hz)] using phaseMean_limit h (z.1-z.2)

theorem phase_average_limit :
    Tendsto (fun T => ∫ z : ℝ × ℝ, phaseMean h T (z.1-z.2) ∂μ.prod μ)
      (cocompact ℝ) (𝓝 (collision μ : ℂ)) :=
  phase_average_law h (μ.prod μ)

theorem mixed_wiener :
    Tendsto (fun T => ∫ u, (∫ E, phase h E (T*u) ∂μ) *
      conj (∫ F, phase h F (T*u) ∂ν) ∂window) (cocompact ℝ)
      (𝓝 ((μ.prod ν).real (diagonal ℝ) : ℂ)) := by
  simp_rw [← phase_average_mixed]
  exact phase_average_law h (μ.prod ν)

theorem wiener :
    Tendsto (timeMean (fun t => ‖∫ E, phase h E t ∂μ‖ ^ 2))
      (cocompact ℝ) (𝓝 (collision μ)) := by
  have ht := (phase_average_limit h μ).re
  simpa only [phase_average_product, Complex.ofReal_re, RCLike.re_eq_complex_re] using ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem survival_mean (x : H) :
    Tendsto (timeMean (fun t => ‖⟪x,evolve T sa h t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 (collision ((resolution T sa).diagonalMeasure x))) := by
  simp_rw [autocorrelation]
  exact wiener h _

end QM.Spectral
