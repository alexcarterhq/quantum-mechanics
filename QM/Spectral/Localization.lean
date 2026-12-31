module

public import QM.Spectral.Events
public import Mathlib.MeasureTheory.Measure.Support
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectral localization and residual norms

An energy distribution supported within radius R of E puts the vector in
the operator domain and bounds the relative residual by R. Absence of
spectral weight inside that radius gives the reverse estimate. Applied to
an approximate eigenstate, Chebyshev's inequality bounds the probability
of measuring an energy outside any chosen window.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem residual_integrable (x : T.domain) (E : ℝ) :
    Integrable (fun r => (r - E) ^ 2) ((resolution T sa).diagonalMeasure (x : H)) := by
  have hi : MemLp (fun r : ℝ => r) 2 ((resolution T sa).diagonalMeasure (x : H)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((domain_iff_second_moment T sa x).mp x.property)
  exact (hi.sub (memLp_const E)).integrable_sq

theorem diagonal_const (x : H) (a : ℝ) :
    (∫ _r, a ^ 2 ∂(resolution T sa).diagonalMeasure x) = (a * ‖x‖) ^ 2 := by
  rw [integral_const, Measure.real_def, WOTSpectralMeasure.diagonalMeasure_univ,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm, mul_pow]

/-- Bounded spectral support implies domain membership and a norm bound. -/
theorem localized_residual (x : H) (E R : ℝ) (hR : 0 ≤ R)
    (hl : ∀ᵐ r ∂(resolution T sa).diagonalMeasure x, |r-E| ≤ R) :
    ∃ hx : x ∈ T.domain, ‖T ⟨x,hx⟩ - (E : ℂ) • x‖ ≤ R * ‖x‖ := by
  have hi : MemLp (fun r : ℝ => r) 2 ((resolution T sa).diagonalMeasure x) := by
    refine MemLp.of_bound (by fun_prop) (R + |E|) ?_
    filter_upwards [hl] with r hr
    rw [Real.norm_eq_abs]
    linarith [(abs_sub_abs_le_abs_sub r E).trans hr]
  have hx := (domain_iff_second_moment T sa x).mpr hi.integrable_sq
  refine ⟨hx, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp ?_⟩
  have h := integral_mono_ae (residual_integrable T sa ⟨x,hx⟩ E)
    (integrable_const (R ^ 2)) (by
      filter_upwards [hl] with r hr
      exact sq_le_sq.mpr (hr.trans (le_abs_self _)))
  rw [residual_diagonal, diagonal_const] at h
  exact h

/-- Excluding the open ball reverses the residual inequality. -/
theorem residual_lower (x : T.domain) (E R : ℝ) (hR : 0 ≤ R)
    (hl : ∀ᵐ r ∂(resolution T sa).diagonalMeasure (x : H), R ≤ |r-E|) :
    R * ‖(x : H)‖ ≤ ‖T x - (E : ℂ) • (x : H)‖ := by
  have h := integral_mono_ae (integrable_const (R ^ 2))
    (residual_integrable T sa x E) (by
      filter_upwards [hl] with r hr
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hR]))
  rw [residual_diagonal, diagonal_const] at h
  exact (sq_le_sq₀ (mul_nonneg hR (norm_nonneg _)) (norm_nonneg _)).mp h

theorem residual_ball (x : H) (E R : ℝ) (hR : 0 ≤ R) :
    let y := event T sa (Metric.ball E R) x
    ∃ hy : y ∈ T.domain, ‖T ⟨y,hy⟩ - (E : ℂ) • y‖ ≤ R * ‖y‖ := by
  apply localized_residual T sa _ E R hR
  rw [diagonal_event T sa measurableSet_ball]
  filter_upwards [ae_restrict_mem (μ := (resolution T sa).diagonalMeasure x)
    (measurableSet_ball (x := E) (ε := R))] with r hr
  exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq] using hr)

/-- Quantitative energy resolution from the measured residual. -/
theorem energy_tail (x : T.domain) (hx : ‖(x : H)‖ = 1) (E R : ℝ) (hR : 0 < R) :
    (energyLaw T sa x hx : Measure ℝ).real (Metric.ball E R)ᶜ ≤
      (‖T x - (E : ℂ) • (x : H)‖ / R) ^ 2 := by
  have he : (Metric.ball E R)ᶜ = {r : ℝ | R ^ 2 ≤ (r-E) ^ 2} := by
    ext r
    simp only [Set.mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt,
      Set.mem_ofPred_eq, sq_le_sq, abs_of_pos hR]
  rw [he, div_pow, le_div_iff₀ (sq_pos_of_pos hR), mul_comm, ← residual_norm T sa x hx E]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun r => sq_nonneg (r-E))
    (residual_integrable T sa x E) _

end QM.Spectral
