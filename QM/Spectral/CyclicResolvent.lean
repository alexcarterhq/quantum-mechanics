module

public import QM.Spectral.CyclicProjection
public import QM.Stone

/-!
# Passing from resolvent powers to the spectral cyclic space
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- A bounded symmetry of the group preserves the full generator domain. -/
theorem generator_commute (h : Hbar) (P : H →L[ℂ] H)
    (hp : ∀ t, evolve T sa h t * P = P * evolve T sa h t) (x : T.domain) :
    ∃ hx : P x.val ∈ T.domain, T ⟨P x.val,hx⟩ = P (T x) := by
  have he : (fun t => evolve T sa h t (P x.val)) =
      P ∘ (fun t => evolve T sa h t x.val) :=
    funext fun t => DFunLike.congr_fun (hp t) x.val
  have hd := (derivative T sa h x 0).differentiableAt.hasDerivAt
  have hd' := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hm : P x.val ∈ T.domain := by
    rw [domain_iff_differentiable T sa h _ 0,he]
    exact hd'.differentiableAt
  refine ⟨hm, ?_⟩
  rw [← generator_at_zero h T sa ⟨_,hm⟩,← generator_at_zero h T sa x,map_smul]
  change (_ : ℂ) • deriv (fun t => evolve T sa h t (P x.val)) 0 = _
  rw [he]
  exact congrArg (fun y : H => (Complex.I * (h.val : ℂ)) • y) hd'.deriv

theorem eventSpan_resolvent {E : ℝ} (he : (E : ℂ) ∈ T.resolventSet)
    (v : H) {x : H} (hx : x ∈ eventSpan T sa v) :
    T.resolventLM (E : ℂ) x ∈ eventSpan T sa v := by
  let h : Hbar := ⟨1, zero_lt_one⟩
  let P := (eventSpan T sa v).starProjection
  obtain ⟨hm,ha⟩ := generator_commute T sa h P (eventSpan_evolve_commute T sa v h)
    ⟨_,LinearPMap.resolventLM_apply_mem_domain he x⟩
  apply Submodule.starProjection_eq_self_iff.mp
  symm
  refine LinearPMap.resolventLM_apply_eq he hm ?_
  rw [ha,← map_smul,← map_sub,LinearPMap.smul_resolventLM_apply_sub_apply he x]
  exact Submodule.starProjection_eq_self_iff.mpr hx

theorem resolventSpan_le_eventSpan {E : ℝ} (he : (E : ℂ) ∈ T.resolventSet)
    (v : H) : resolventSpan T E v ≤ eventSpan T sa v := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (eventSpan_closed T sa v)
  rintro _ ⟨n,rfl⟩
  change (T.resolventLM (E : ℂ) ^ n) v ∈ eventSpan T sa v
  induction n with
  | zero =>
    rw [pow_zero]
    exact self_mem_eventSpan T sa v
  | succ n ih =>
    rw [pow_succ']
    exact eventSpan_resolvent T sa he v ih

end QM.Spectral
