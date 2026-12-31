module

public import QM.Spectral.Support

/-!
# Norm convergence of a resolution into disjoint spectral bands

A finite partial sum of the filtered vectors leaves a residual whose
squared norm is exactly the missing spectral weight. Countable additivity
then gives unconditional convergence in the Hilbert norm.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics Filter
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)
variable {ι : Type*} {S : ι → Set ℝ}

theorem event_biUnion (s : Finset ι) (hs : (s : Set ι).PairwiseDisjoint S)
    (hm : ∀ i ∈ s, MeasurableSet (S i)) (x : H) :
    event T sa (⋃ i ∈ s, S i) x = ∑ i ∈ s, event T sa (S i) x := by
  let A : (H →WOT[ℂ] H) →+ H :=
    { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change A ((resolution T sa).toVectorMeasure (⋃ i ∈ s, S i)) = _
  rw [VectorMeasure.of_biUnion_finset hs hm, map_sum]
  rfl

theorem event_sdiff {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (hi : t ⊆ s) :
    event T sa (s \ t) = event T sa s - event T sa t := by
  unfold event
  rw [VectorMeasure.of_sdiff ht hs hi, ContinuousLinearMapWOT.toCLM_sub]

theorem event_weight {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    ‖event T sa s x‖ ^ 2 = ((resolution T sa).diagonalMeasure x).real s := by
  rw [Measure.real_def, WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem partial_error {s : Set ℝ} (hs : MeasurableSet s) (F : Finset ι)
    (hd : (F : Set ι).PairwiseDisjoint S) (hm : ∀ i ∈ F, MeasurableSet (S i))
    (hi : ∀ i ∈ F, S i ⊆ s) (x : H) :
    ‖(∑ i ∈ F, event T sa (S i) x) - event T sa s x‖ ^ 2 =
      ((resolution T sa).diagonalMeasure x).real s -
        ∑ i ∈ F, ((resolution T sa).diagonalMeasure x).real (S i) := by
  have hb := F.measurableSet_biUnion hm
  have hsub : (⋃ i ∈ F, S i) ⊆ s := Set.iUnion₂_subset hi
  rw [norm_sub_rev, ← event_biUnion T sa F hd hm x]
  change ‖(event T sa s - event T sa (⋃ i ∈ F, S i)) x‖ ^ 2 = _
  rw [← event_sdiff T sa hs hb hsub, event_weight T sa (hs.diff hb), measureReal_sdiff hsub hb,
    measureReal_biUnion_finset hd hm]

theorem event_hasSum [Countable ι] (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hm : ∀ i, MeasurableSet (S i)) (x : H) :
    HasSum (fun i => event T sa (S i) x) (event T sa (⋃ i, S i) x) := by
  let μ := (resolution T sa).diagonalMeasure x
  have he : μ (⋃ i, S i) = ∑' i, μ (S i) := measure_iUnion hd hm
  have hp : HasSum (fun i => μ.real (S i)) (μ.real (⋃ i, S i)) := by
    have hf : ∑' i, μ (S i) ≠ ⊤ := he ▸ measure_ne_top μ _
    rw [Measure.real_def, he, ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (S i))]
    exact ENNReal.hasSum_toReal hf
  have ht := (tendsto_const_nhds (x := μ.real (⋃ i, S i)) |>.sub hp).sqrt
  rw [sub_self, Real.sqrt_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine ht.congr fun F => ?_
  have hF : (F : Set ι).PairwiseDisjoint S := fun i _ j _ hn => hd hn
  have h := partial_error T sa (MeasurableSet.iUnion hm) F hF
    (fun i _ => hm i) (fun i _ => Set.subset_iUnion S i) x
  exact (congrArg Real.sqrt h.symm).trans (Real.sqrt_sq (norm_nonneg _))

end QM.Spectral
