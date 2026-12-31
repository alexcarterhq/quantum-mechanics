module

public import QM.Spectral.CyclicProjection

/-!
# Bounded Borel approximation in a cyclic space
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set ContinuousLinearMapWOT WOTSpectralMeasure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- Every finite linear combination of events comes from a bounded measurable
multiplier. The representation need not be unique off the spectral support. -/
theorem eventSpan_finite (v : H) {u : H}
    (hu : u ∈ Submodule.span ℂ {y : H | ∃ B : Set ℝ, MeasurableSet B ∧ event T sa B v = y}) :
    ∃ (f : ℝ → ℂ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C),
      (resolution T sa).boundedIntegral f hf hb v = u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B,hB,rfl⟩ := hx
    exact ⟨_,_,_,DFunLike.congr_fun (boundedIntegral_indicator (resolution T sa) hB) v⟩
  | zero =>
    have hz := boundedIntegral_const (resolution T sa) (0 : ℂ)
    exact ⟨_,_,_,(DFunLike.congr_fun hz v).trans (zero_smul ℂ v)⟩
  | add x y _ _ ih jh =>
    obtain ⟨f,hf,hb,rfl⟩ := ih
    obtain ⟨g,hg,hc,rfl⟩ := jh
    exact ⟨_,_,_,DFunLike.congr_fun (boundedIntegral_add (resolution T sa) hf hg hb hc) v⟩
  | smul a x _ ih =>
    obtain ⟨f,hf,hb,rfl⟩ := ih
    exact ⟨_,_,_,DFunLike.congr_fun (boundedIntegral_smul (resolution T sa) a hf hb) v⟩

theorem eventSpan_approximate (v : H) {w : H} (hw : w ∈ eventSpan T sa v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ → ℂ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C),
      ‖(resolution T sa).boundedIntegral f hf hb v - w‖ < ε := by
  obtain ⟨u,hu,huw⟩ := Metric.mem_closure_iff.mp hw ε hε
  obtain ⟨f,hf,hb,rfl⟩ := eventSpan_finite T sa v hu
  rw [dist_comm,dist_eq_norm] at huw
  exact ⟨f,hf,hb,huw⟩

theorem norm_event_le (A : Set ℝ) (x : H) : ‖event T sa A x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (Projective.weight_le (event_projection T sa A) x) (norm_nonneg _)

theorem boundedIntegral_estimate {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hc : 0 ≤ C)
    (hbf : ∀ E, ‖f E‖ ≤ C) (x : H) :
    ‖(resolution T sa).boundedIntegral f hf ⟨C,hbf⟩ x‖ ≤ C * ‖x‖ := by
  have hb := boundedIntegral_norm_le_of_bound (resolution T sa) hf hc hbf
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end QM.Spectral
