module

public import QM.Spectral.Expansion

/-!
# Ranges of sharp spectral filters

Equality on the spectral support suffices for equality of projections.
Disjoint spectral sets give disjoint subspaces and a finite band union
gives the algebraic sum of its subspaces.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)
variable {s t : Set ℝ}

theorem event_subset_eq (hs : MeasurableSet s) (ht : MeasurableSet t) (hi : t ⊆ s)
    (h : ∀ e : ℝ, (e : ℂ) ∈ T.spectrum → e ∈ s → e ∈ t) :
    event T sa s = event T sa t := by
  apply sub_eq_zero.mp
  rw [← event_sdiff T sa hs ht hi]
  apply ContinuousLinearMap.ext
  intro x
  apply (diagonal_zero_iff T sa (hs.diff ht) x).mp
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_spectrum T sa x] with e he hx
  exact hx.2 (h e he hx.1)

theorem event_eq_of_spectrum (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ e : ℝ, (e : ℂ) ∈ T.spectrum → (e ∈ s ↔ e ∈ t)) :
    event T sa s = event T sa t := by
  have hst := hs.inter ht
  exact (event_subset_eq T sa hs hst Set.inter_subset_left
    fun e he h' => ⟨h', (h e he).mp h'⟩).trans
    (event_subset_eq T sa ht hst Set.inter_subset_right
      fun e he h' => ⟨(h e he).mpr h', h'⟩).symm

abbrev band (s : Set ℝ) : Submodule ℂ H := (event T sa s).toLinearMap.range

theorem mem_band (hs : MeasurableSet s) (x : H) :
    x ∈ band T sa s ↔ ∀ᵐ r ∂(resolution T sa).diagonalMeasure x, r ∈ s := by
  rw [← event_fixed_iff T sa hs x]
  constructor
  · rintro ⟨v,rfl⟩
    exact Projective.project_twice (event_projection T sa _) v
  · exact fun h => ⟨x,h⟩

theorem band_mono (hs : MeasurableSet s) (ht : MeasurableSet t) (hi : s ⊆ t) :
    band T sa s ≤ band T sa t := by
  intro x hx
  rw [mem_band T sa ht]
  exact ((mem_band T sa hs x).mp hx).mono fun _ hr => hi hr

theorem band_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    Disjoint (band T sa s) (band T sa t) := by
  apply Submodule.disjoint_def.mpr
  intro x hxs hxt
  have hz : (resolution T sa).diagonalMeasure x s = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact ((mem_band T sa ht x).mp hxt).mono fun _ hr h' => Set.disjoint_left.mp hd h' hr
  exact ((event_fixed_iff T sa hs x).mpr ((mem_band T sa hs x).mp hxs)).symm.trans
    ((diagonal_zero_iff T sa hs x).mp hz)

theorem band_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    band T sa (s ∪ t) = band T sa s ⊔ band T sa t := by
  refine le_antisymm ?_ (sup_le (band_mono T sa hs (hs.union ht) Set.subset_union_left)
    (band_mono T sa ht (hs.union ht) Set.subset_union_right))
  rintro _ ⟨x,rfl⟩
  have h : (s ∪ t) \ s ⊆ t := fun _ hy => hy.1.resolve_left hy.2
  have hi := band_mono T sa ((hs.union ht).diff hs) ht h
  exact Submodule.mem_sup.mpr ⟨event T sa s x, ⟨x,rfl⟩, event T sa ((s ∪ t) \ s) x,
    hi ⟨x,rfl⟩, by
      rw [event_sdiff T sa (hs.union ht) hs Set.subset_union_left]
      exact add_sub_cancel _ _⟩

end QM.Spectral
