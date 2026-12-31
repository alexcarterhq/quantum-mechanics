module

public import QM.Spectral
public import QM.Wave.MomentUncertainty

/-!
# Quadratic moments for arbitrary self-adjoint observables

For an arbitrary unit state the variance of an observable's spectral
probability measure is finite exactly on the operator domain, and there
it equals the squared norm of the centered operator applied to the state.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open WOTSpectralMeasure
open LinearPMap (expectedValue variance)
open scoped ENNReal

namespace QM.Wave

theorem quadraticMoment_finite_iff (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    quadraticMoment μ a ≠ ⊤ ↔ Integrable (fun x : ℝ => x ^ 2) μ := by
  have hs : AEStronglyMeasurable (fun x : ℝ => x - a) μ :=
    (measurable_id.sub measurable_const).aestronglyMeasurable
  have hsq : AEStronglyMeasurable (fun x : ℝ => (x - a) ^ 2) μ := hs.pow 2
  rw [quadraticMoment, ← lt_top_iff_ne_top,
    ← hasFiniteIntegral_iff_ofReal (f := fun x : ℝ => (x - a) ^ 2)
      (Eventually.of_forall fun x => sq_nonneg _),
    ← memLp_two_iff_integrable_sq (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
  constructor
  · intro h
    have hm := (memLp_two_iff_integrable_sq hs).mpr ⟨hsq, h⟩
    exact (hm.add (memLp_const a)).ae_eq (Eventually.of_forall fun x => sub_add_cancel x a)
  · intro h
    exact ((memLp_two_iff_integrable_sq hs).mp (h.sub (memLp_const a))).hasFiniteIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- The variance criterion also works for unnormalized finite measures. -/
theorem spectral_variance_finite_iff (ψ : H) :
    distributionVariance ((Spectral.resolution T sa).diagonalMeasure ψ) ≠ ⊤ ↔
      ψ ∈ T.domain := by
  rw [distributionVariance, ne_eq, iInf_eq_top, not_forall,
    Spectral.domain_iff_second_moment T sa ψ]
  exact ⟨fun ⟨a, h⟩ => (quadraticMoment_finite_iff _ a).mp h,
    fun h => ⟨0, (quadraticMoment_finite_iff _ 0).mpr h⟩⟩

private theorem maximal_quadratic_moment (S : WOTSpectralMeasure ℝ H)
    (ψ : S.maximalSpectralIntegral.domain) (a : ℝ) :
    quadraticMoment (S.diagonalMeasure (ψ : H)) a =
      ENNReal.ofReal (‖S.maximalSpectralIntegral ψ - (a : ℂ) • (ψ : H)‖ ^ 2) := by
  have hm := S.boundedIntegral_sub_maximal_norm_sq
    (g := fun _ => Complex.I * (a : ℂ)) measurable_const
    ⟨‖Complex.I * (a : ℂ)‖, fun _ => le_rfl⟩ (ψ : H) ψ.property
  rw [boundedIntegral_const] at hm
  change ENNReal.ofReal
    (‖(Complex.I * (a : ℂ)) • (ψ : H) - Complex.I • S.maximalSpectralIntegral ψ‖ ^ 2) =
    _ at hm
  rw [← smul_smul, ← smul_sub, norm_smul, Complex.norm_I, one_mul, norm_sub_rev] at hm
  rw [hm, quadraticMoment]
  apply lintegral_congr
  intro r
  rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, norm_sub_rev, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Every shifted second moment follows directly from the spectral integral. -/
theorem spectral_quadratic_moment (ψ : T.domain) (a : ℝ) :
    quadraticMoment ((Spectral.resolution T sa).diagonalMeasure (ψ : H)) a =
      ENNReal.ofReal (‖T ψ - (a : ℂ) • (ψ : H)‖ ^ 2) := by
  have he := maximal_quadratic_moment (Spectral.resolution T sa)
  have ht : (Spectral.resolution T sa).maximalSpectralIntegral = T :=
    cayleyRealSpectralMeasure_eq_maximal T sa
  rw [ht] at he
  exact he ψ a

/-- The spectral and operator definitions of variance coincide. -/
theorem spectral_variance (ψ : T.domain) (hn : ‖(ψ : H)‖ = 1) :
    distributionVariance ((Spectral.resolution T sa).diagonalMeasure (ψ : H)) =
      ENNReal.ofReal (variance T ψ) := by
  have he (a : ℝ) :
      quadraticMoment ((Spectral.resolution T sa).diagonalMeasure (ψ : H)) a =
        ENNReal.ofReal (variance T ψ + (expectedValue T ψ - a) ^ 2) :=
    (spectral_quadratic_moment T sa ψ a).trans (congrArg ENNReal.ofReal
      (variance_bias T (LinearPMap.IsSelfAdjoint.isSymmetric sa) ψ hn a))
  unfold distributionVariance
  refine le_antisymm ((iInf_le _ (expectedValue T ψ)).trans ?_) (le_iInf fun a => ?_)
  · rw [he, sub_self, zero_pow two_ne_zero, add_zero]
  · rw [he]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

/-- Finiteness of the spectral variance detects strong time differentiability. -/
theorem spectral_variance_differentiable_iff (h : Hbar) (ψ : H) (t : ℝ) :
    distributionVariance ((Spectral.resolution T sa).diagonalMeasure ψ) ≠ ⊤ ↔
      DifferentiableAt ℝ (fun r => Spectral.evolve T sa h r ψ) t :=
  (spectral_variance_finite_iff T sa ψ).trans (Spectral.domain_iff_differentiable T sa h ψ t)

end QM.Wave
