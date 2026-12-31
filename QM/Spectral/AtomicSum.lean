module

public import QM.Spectral.PointSpace

/-!
# Unconditional expansion of the pure point projection
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem sharp_support (x : H) : (Function.support (fun E : ℝ => event T sa {E} x)).Countable := by
  refine Countable.mono ?_ (countable_atoms ((resolution T sa).diagonalMeasure x))
  intro E h h0
  exact h ((diagonal_zero_iff T sa (measurableSet_singleton E) x).mp h0)

theorem sharp_sum_on {A : Set ℝ} (hc : A.Countable) (x : H) :
    HasSum (fun E : A => event T sa {E.val} x) (event T sa A x) := by
  have := hc.to_subtype
  have hd : Pairwise (fun i j : A => Disjoint ({i.val} : Set ℝ) {j.val}) :=
    fun _ _ h => disjoint_singleton.mpr (fun he => h (Subtype.ext he))
  have hs := event_hasSum T sa (S := fun E : A => {E.val}) hd
    (fun _ => measurableSet_singleton _) x
  rw [iUnion_subtype,biUnion_of_singleton] at hs
  exact hs

theorem event_countable_point {A : Set ℝ} (hc : A.Countable) (x : H) :
    event T sa A x ∈ pointSpace T sa := by
  refine (pointSpace_closed T sa).mem_of_tendsto (sharp_sum_on T sa hc x) ?_
  exact Eventually.of_forall fun _ => Submodule.sum_mem _ fun E _ => sharp_mem_pointSpace T sa _ _

theorem pointPart_eq_event (x : H) {A : Set ℝ} (hc : A.Countable)
    (hs : Function.support (fun E : ℝ => event T sa {E} x) ⊆ A) :
    pointPart T sa x = event T sa A x := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (event_countable_point T sa hc x) ?_
  rw [pointSpace_orthogonal,mem_continuousSpace]
  intro E
  rw [map_sub]
  change event T sa {E} x - (event T sa {E} * event T sa A) x = 0
  rw [event_mul T sa (measurableSet_singleton _) hc.measurableSet]
  by_cases he : E ∈ A
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr he),sub_self]
  · have hz : event T sa {E} x = 0 := by
      by_contra h
      exact he (hs h)
    rw [(disjoint_singleton_left.mpr he).inter_eq,hz]
    have h0 : (resolution T sa).diagonalMeasure x ∅ = 0 := measure_empty
    rw [(diagonal_zero_iff T sa MeasurableSet.empty x).mp h0,sub_zero]

/-- The net is indexed by *all* finite sets of energies, so no order of
summation, enumeration of eigenvalues or choice of eigenbasis is needed. -/
theorem sharp_sum (x : H) :
    HasSum (fun E : ℝ => event T sa {E} x) (pointPart T sa x) := by
  rw [pointPart_eq_event T sa x (sharp_support T sa x) (Subset.refl _)]
  exact (hasSum_subtype_iff_of_support_subset (Subset.refl _)).mp
    (sharp_sum_on T sa (sharp_support T sa x) x)

end QM.Spectral
