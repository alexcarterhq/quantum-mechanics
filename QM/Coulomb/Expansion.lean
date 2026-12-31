module

public import QM.Coulomb.Measurement
public import QM.Spectral.Expansion

/-!
# Hydrogen bound-state expansion in the Hilbert norm

The negative-energy part of every vector is the norm-convergent sum of
the principal level components. The same expansion evolves term by term.
The error after truncation has an exact probability interpretation.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory Constants
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

/-- The entire bound part of an input, with its original normalization. -/
abbrev boundFilter := energyFilter H (Set.Iio 0)

/-- The complementary part at and above ionization. -/
abbrev continuumFilter := energyFilter H (Set.Ici 0)

theorem filter_decomposition (x : SpaceDHilbertSpace 3) :
    boundFilter H x + continuumFilter H x = x := by
  have h := Spectral.event_sdiff _ (closure_self_adjoint H) MeasurableSet.univ
    (measurableSet_Iio (a := 0)) (Set.subset_univ _)
  rw [← Set.compl_eq_univ_sdiff, Set.compl_Iio] at h
  have hu : energyFilter H Set.univ = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    exact (Spectral.event_fixed_iff _ _ MeasurableSet.univ y).mpr
      (Filter.Eventually.of_forall fun r => Set.mem_univ r)
  change continuumFilter H = energyFilter H Set.univ - boundFilter H at h
  rw [h, hu]
  change boundFilter H x + (x - boundFilter H x) = x
  exact add_sub_cancel _ _

theorem bound_filter_eq (hk : 0 < H.k) :
    boundFilter H = energyFilter H (Set.range H.energyLevel) := by
  have hm := (Set.countable_range H.energyLevel).measurableSet
  have hs : Set.range H.energyLevel ⊆ Set.Iio 0 := by
    rintro _ ⟨n,rfl⟩
    exact energy_negative H hk n
  have h := Spectral.event_sdiff _ (closure_self_adjoint H) measurableSet_Iio hm hs
  apply sub_eq_zero.mp
  rw [← h]
  apply ContinuousLinearMap.ext
  intro x
  apply (Spectral.diagonal_zero_iff _ (closure_self_adjoint H) (measurableSet_Iio.diff hm) x).mp
  have hz : Set.Iio (0 : ℝ) \ Set.range H.energyLevel =ᵐ[energyMeasure H x] (∅ : Set ℝ) := by
    filter_upwards [bound_ae H hk x] with e he
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, he, and_not_self]
  exact (measure_congr hz).trans (measure_empty)

theorem level_disjoint (hk : 0 < H.k) :
    Pairwise (fun m n => Disjoint ({H.energyLevel m} : Set ℝ) {H.energyLevel n}) :=
  fun _ _ hn => Set.disjoint_singleton.mpr
    ((H.energyLevel_strictMono (by decide) hk.ne').injective.ne hn)

/-- Equality holds in L² for all input vectors, with no derivative requirements. -/
theorem bound_hasSum (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    HasSum (fun n => levelFilter H n x) (boundFilter H x) := by
  rw [bound_filter_eq H hk, ← Set.iUnion_singleton_eq_range]
  exact Spectral.event_hasSum _ (closure_self_adjoint H) (level_disjoint H hk)
    (fun _ => measurableSet_singleton _) x

theorem level_phase (n : ℕ) (x : SpaceDHilbertSpace 3) (t : ℝ) :
    propagator H t (levelFilter H n x) =
      Spectral.phase ℏ (H.energyLevel n) t • levelFilter H n x := by
  obtain ⟨hd,he⟩ := Spectral.singleton_eigen _ (closure_self_adjoint H) x (H.energyLevel n)
  exact Spectral.evolve_eigenvector _ (closure_self_adjoint H) ℏ ⟨_,hd⟩ (H.energyLevel n) he t

theorem bound_evolution (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) (t : ℝ) :
    HasSum (fun n => Spectral.phase ℏ (H.energyLevel n) t • levelFilter H n x)
      (propagator H t (boundFilter H x)) := by
  exact ((bound_hasSum H hk x).mapL (propagator H t)).congr_fun fun n => (level_phase H n x t).symm

theorem bound_truncation (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) (F : Finset ℕ) :
    ‖(∑ n ∈ F, levelFilter H n x) - boundFilter H x‖ ^ 2 =
      (energyMeasure H x).real (Set.Iio 0) - ∑ n ∈ F, ‖levelFilter H n x‖ ^ 2 := by
  have hd : (F : Set ℕ).PairwiseDisjoint (fun n => ({H.energyLevel n} : Set ℝ)) :=
    fun _ _ _ _ hn => level_disjoint H hk hn
  have he := Spectral.partial_error _ (closure_self_adjoint H) measurableSet_Iio F hd
    (fun _ _ => measurableSet_singleton _) (fun i _ => Set.singleton_subset_iff.mpr
      (show H.energyLevel i ∈ Set.Iio 0 from energy_negative H hk i)) x
  have hw (i : ℕ) : ‖levelFilter H i x‖ ^ 2 = (energyMeasure H x).real {H.energyLevel i} :=
    Spectral.event_weight _ _ (measurableSet_singleton _) x
  simp_rw [hw]
  exact he

/-- The discarded probability controls the error uniformly for all times. -/
theorem evolution_truncation (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) (F : Finset ℕ)
    (t : ℝ) :
    ‖(∑ n ∈ F, Spectral.phase ℏ (H.energyLevel n) t • levelFilter H n x) -
      propagator H t (boundFilter H x)‖ ^ 2 =
      (energyMeasure H x).real (Set.Iio 0) - ∑ n ∈ F, ‖levelFilter H n x‖ ^ 2 := by
  simp_rw [← level_phase H]
  rw [← map_sum, ← map_sub]
  unfold propagator
  rw [Spectral.norm_evolve]
  exact bound_truncation H hk x F

end QM.Coulomb
