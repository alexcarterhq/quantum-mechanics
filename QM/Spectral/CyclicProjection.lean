module

public import QM.Spectral.CyclicSpace

/-!
# Reduction by a cyclic spectral projection
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set ContinuousLinearMapWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

instance eventSpan_projection (v : H) : (eventSpan T sa v).HasOrthogonalProjection := by
  have : CompleteSpace (eventSpan T sa v) := (eventSpan_closed T sa v).completeSpace_coe
  infer_instance

theorem event_orthogonal_stable (v : H) {A : Set ℝ} (ha : MeasurableSet A)
    {x : H} (hx : x ∈ (eventSpan T sa v)ᗮ) : event T sa A x ∈ (eventSpan T sa v)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hp := (event_projection T sa A).isSelfAdjoint.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hp]
  exact (Submodule.mem_orthogonal _ _).mp hx _ (eventSpan_stable T sa v ha hy)

theorem eventSpan_commute (v : H) (A : Set ℝ) :
    event T sa A * (eventSpan T sa v).starProjection =
      (eventSpan T sa v).starProjection * event T sa A := by
  by_cases ha : MeasurableSet A
  · let S := eventSpan T sa v
    apply ContinuousLinearMap.ext
    intro y
    have hy := eventSpan_stable T sa v ha (S.starProjection_apply_mem y)
    have hz := event_orthogonal_stable T sa v ha (Submodule.sub_starProjection_mem_orthogonal y)
    have h0 : S.starProjection (event T sa A (y - S.starProjection y)) = 0 := by
      rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hz]
      rfl
    rw [map_sub,map_sub,Submodule.starProjection_eq_self_iff.mpr hy] at h0
    exact (sub_eq_zero.mp h0).symm
  have hz : event T sa A = 0 :=
    (congrArg toCLM ((resolution T sa).toVectorMeasure.not_measurable ha)).trans toCLM_zero
  rw [hz,zero_mul,mul_zero]

theorem eventSpan_bounded_commute (v : H) {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ E, ‖f E‖ ≤ C) :
    let F := toCLM ((resolution T sa).boundedIntegral f hf hb)
    F * (eventSpan T sa v).starProjection = (eventSpan T sa v).starProjection * F := by
  refine WOTSpectralMeasure.boundedIntegral_commute (resolution T sa)
    (T := (eventSpan T sa v).starProjection) (fun A => ?_) hf hb
  exact congrArg ofCLM (eventSpan_commute T sa v A)

theorem eventSpan_integral (v : H) {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ E, ‖f E‖ ≤ C) :
    (resolution T sa).boundedIntegral f hf hb v ∈ eventSpan T sa v := by
  apply Submodule.starProjection_eq_self_iff.mp
  have hc := DFunLike.congr_fun (eventSpan_bounded_commute T sa v hf hb).symm v
  change (eventSpan T sa v).starProjection ((resolution T sa).boundedIntegral f hf hb v) =
    (resolution T sa).boundedIntegral f hf hb ((eventSpan T sa v).starProjection v) at hc
  rw [Submodule.starProjection_eq_self_iff.mpr (self_mem_eventSpan T sa v)] at hc
  exact hc

theorem eventSpan_evolve_commute (v : H) (h : Hbar) (t : ℝ) :
    evolve T sa h t * (eventSpan T sa v).starProjection =
      (eventSpan T sa v).starProjection * evolve T sa h t :=
  eventSpan_bounded_commute T sa v (WOTSpectralMeasure.expFunction_measurable _)
    (WOTSpectralMeasure.expFunction_bounded _)

end QM.Spectral
