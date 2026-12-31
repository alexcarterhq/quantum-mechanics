module

public import QM.Spectral.Localization
import Mathlib.Tactic.Linarith

/-!
# The spectrum as the support of energy measurements

For an arbitrary self-adjoint operator, every neighborhood of a spectral
point passes a nonzero state. Conversely the scalar measure of every
vector is concentrated on the real spectrum. The proofs use the lower
bound on the shifted operator and localized spectral integrals.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem ball_zero_on_resolvent {E : ℝ} (h : (E : ℂ) ∉ T.spectrum) :
    ∃ R : ℝ, 0 < R ∧ event T sa (Metric.ball E R) = 0 := by
  rw [LinearPMap.spectrum_eq, LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain sa,
    Set.notMem_compl_iff] at h
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c/2, half_pos hc, ?_⟩
  ext x
  let y := event T sa (Metric.ball E (c/2)) x
  change y = 0
  obtain ⟨hy,hr⟩ := residual_ball T sa x E (c/2) (half_pos hc).le
  have hn : c * ‖y‖ ≤ c/2 * ‖y‖ := (hb ⟨y,hy⟩).trans hr
  by_contra hne
  exact (mul_lt_mul_of_pos_right (half_lt_self hc) (norm_pos_iff.mpr hne)).not_ge hn

/-- If an entire energy window is invisible, its center is a resolvent point. -/
theorem resolvent_of_ball_zero {E R : ℝ} (hR : 0 < R)
    (h : event T sa (Metric.ball E R) = 0) : (E : ℂ) ∉ T.spectrum := by
  rw [LinearPMap.spectrum_eq, LinearPMap.IsSelfAdjoint.resolventSet'_eq_regularityDomain sa,
    Set.notMem_compl_iff]
  refine ⟨R,hR, fun x => residual_lower T sa x E R hR.le ?_⟩
  have hz := (diagonal_zero_iff T sa (measurableSet_ball (x := E) (ε := R)) x).mpr
    (by rw [h]; rfl)
  rw [ae_iff]
  simpa only [not_le, Metric.ball, Real.dist_eq] using hz

theorem spectrum_iff_event {E : ℝ} :
    (E : ℂ) ∈ T.spectrum ↔ ∀ R : ℝ, 0 < R → event T sa (Metric.ball E R) ≠ 0 := by
  refine ⟨fun h _ hr hz => resolvent_of_ball_zero T sa hr hz h, fun h => ?_⟩
  by_contra he
  obtain ⟨r,hr,hz⟩ := ball_zero_on_resolvent T sa he
  exact h r hr hz

theorem support_subset (x : H) :
    ((resolution T sa).diagonalMeasure x).support ⊆ {E : ℝ | (E : ℂ) ∈ T.spectrum} := by
  intro E he
  by_contra h
  obtain ⟨r,hr,hz⟩ := ball_zero_on_resolvent T sa (E := E) h
  have hp := (Measure.mem_support_iff_forall _).mp he _ (Metric.ball_mem_nhds E hr)
  exact hp.ne' ((diagonal_zero_iff T sa measurableSet_ball x).mpr (by rw [hz]; rfl))

/-- No domain or normalization hypothesis is needed for spectral support. -/
theorem ae_spectrum (x : H) :
    ∀ᵐ E : ℝ ∂(resolution T sa).diagonalMeasure x, (E : ℂ) ∈ T.spectrum :=
  Filter.mem_of_superset Measure.support_mem_ae (support_subset T sa x)

/-- A window is physically realizable with probability one whenever its
interior meets the spectrum. Here the window is centered at a spectral point. -/
theorem prepare_window {E : ℝ} (hE : (E : ℂ) ∈ T.spectrum) {R : ℝ} (hR : 0 < R) :
    ∃ x : T.domain, ∃ hx : ‖(x : H)‖ = 1,
      (energyLaw T sa x hx : Measure ℝ) (Metric.ball E R) = 1 ∧
        ‖T x - (E : ℂ) • (x : H)‖ ≤ R := by
  let P := event T sa (Metric.ball E R)
  have hp := (spectrum_iff_event T sa).mp hE R hR
  obtain ⟨x,hx⟩ : ∃ x : H, P x ≠ 0 := by
    by_contra! h
    exact hp (ContinuousLinearMap.ext h)
  let y := ((‖P x‖ : ℂ)⁻¹) • P x
  have hn : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  have hf : P y = y := by
    unfold y
    rw [map_smul, Projective.project_twice (event_projection T sa _)]
  have ha := (event_fixed_iff T sa measurableSet_ball y).mp hf
  obtain ⟨hd,he⟩ := localized_residual T sa y E R hR.le (by
    filter_upwards [ha] with r hr
    exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq] using hr))
  refine ⟨⟨y,hd⟩, hn, ?_, by simpa only [hn, mul_one] using he⟩
  change (resolution T sa).diagonalMeasure y (Metric.ball E R) = 1
  rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem ha,
    WOTSpectralMeasure.diagonalMeasure_univ, hn, one_pow, ENNReal.ofReal_one]

end QM.Spectral
