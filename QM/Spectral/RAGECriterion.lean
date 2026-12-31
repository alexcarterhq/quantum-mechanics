module

public import QM.Spectral.RAGE

/-!
# The compact-probe criterion for the continuous spectral subspace
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

omit [CompleteSpace H] in
theorem compact_graph {K : H →L[ℂ] H} (hk : IsCompactOperator K) : GraphCompact T K := by
  intro u A _ hu _
  obtain ⟨s,hs,hm⟩ := hk.image_closedBall_subset_compact A
  have hr (n : ℕ) : K (u n).val ∈ s :=
    hm ⟨(u n).val,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n,rfl⟩
  obtain ⟨_,_,φ,hφ,ht⟩ := hs.tendsto_subseq hr
  exact ⟨φ,hφ,ht.cauchySeq⟩

omit [CompleteSpace H] in
theorem compact_rank_one (x y : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  have hc : IsCompactOperator (id : ℂ → ℂ) := isCompactOperator_id
  have h := (hc.comp_clm (innerSL ℂ y)).clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight x)
  have he : ⇑(InnerProductSpace.rankOne ℂ x y) =
      ((ContinuousLinearMap.id ℂ ℂ).smulRight x) ∘ id ∘ (innerSL ℂ y) :=
    funext fun z => InnerProductSpace.rankOne_apply x y z
  rwa [he]

/-- To detect the converse it suffices to use the rank-one probe
corresponding to the initial ray. -/
theorem rage_iff (x : H) :
    ContinuousState T sa x ↔ ∀ K : H →L[ℂ] H, IsCompactOperator K →
      Tendsto (timeMean (fun t => ‖K (evolve T sa h t x)‖ ^ 2)) (cocompact ℝ) (𝓝 0) := by
  refine ⟨fun hx K hk => rage T sa h hx (compact_graph T hk),?_⟩
  intro ha
  by_cases hz : x = 0
  · intro E
    rw [hz,map_zero]
  have ht := ha _ (compact_rank_one x x)
  have hs := (survival_mean h T sa x).mul_const (‖x‖ ^ 2)
  have he : collision ((resolution T sa).diagonalMeasure x) * ‖x‖ ^ 2 = 0 := by
    apply tendsto_nhds_unique hs
    refine ht.congr' (Eventually.of_forall fun r => ?_)
    simp only [timeMean,InnerProductSpace.rankOne_apply,norm_smul,mul_pow,
      integral_mul_const]
  rw [continuousState_iff, ← collision_zero_iff]
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

/-- The same characterization holds when every graph-compact probe
is allowed. This includes bounded position cutoffs for Coulomb dynamics. -/
theorem graph_rage_iff (x : H) :
    ContinuousState T sa x ↔ ∀ K : H →L[ℂ] H, GraphCompact T K →
      Tendsto (timeMean (fun t => ‖K (evolve T sa h t x)‖ ^ 2)) (cocompact ℝ) (𝓝 0) :=
  ⟨fun hx _ hk => rage T sa h hx hk,fun h' =>
    (rage_iff T sa h x).mpr fun K hk => h' K (compact_graph T hk)⟩

end QM.Spectral
