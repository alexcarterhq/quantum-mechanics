module

public import QM.Coulomb.Spectrum
public import QM.Spectral.Support

/-!
# Bound and continuum outcomes of a hydrogen energy measurement

The probability of a negative outcome is the sum of the orbital level
weights for every input. Each level filter has the predicted rank. In
the continuum no countable energy set has positive probability, although
each open window centered at a continuum energy can have probability one.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory
open scoped InnerProductSpace ENNReal

variable (H : HydrogenAtom 3)

/-- Unnormalized scalar energy measure, including branch states. -/
abbrev energyMeasure (x : SpaceDHilbertSpace 3) : Measure ℝ :=
  (Spectral.resolution (hamiltonian H) (closure_self_adjoint H)).diagonalMeasure x

/-- Sharp projector of the self-adjoint Coulomb Hamiltonian. -/
abbrev energyFilter (s : Set ℝ) :=
  Spectral.event (hamiltonian H) (closure_self_adjoint H) s

abbrev levelFilter (n : ℕ) := energyFilter H {H.energyLevel n}

theorem level_range (n : ℕ) :
    (levelFilter H n).toLinearMap.range = eigenspace H (H.energyLevel n) := by
  ext u
  rw [mem_eigenspace_iff, ← Spectral.fixed_singleton _ (closure_self_adjoint H) u]
  constructor
  · rintro ⟨v,rfl⟩
    exact Projective.project_twice (Spectral.event_projection _ (closure_self_adjoint H) _) v
  · exact fun h => ⟨u,h⟩

theorem level_rank (hk : 0 < H.k) (n : ℕ) :
    Module.finrank ℂ (levelFilter H n).toLinearMap.range = (n+1)^2 := by
  rw [level_range, multiplicity H hk]

theorem bound_ae (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    Set.Iio (0 : ℝ) =ᵐ[energyMeasure H x] Set.range H.energyLevel := by
  filter_upwards [Spectral.ae_spectrum _ (closure_self_adjoint H) x] with e he
  change e < 0 ↔ e ∈ Set.range H.energyLevel
  constructor
  · exact fun h => ((spectrum_iff H hk).mp he).resolve_right (not_le.mpr h)
  · rintro ⟨n,rfl⟩
    exact energy_negative H hk n

/-- All negative energy weight is accounted for by the individual levels. -/
theorem bound_weight (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    HasSum (fun n => ‖levelFilter H n x‖ ^ 2) ((energyMeasure H x).real (Set.Iio 0)) := by
  let μ := energyMeasure H x
  let S := fun n => ({H.energyLevel n} : Set ℝ)
  have hs : Pairwise (fun i j => Disjoint (S i) (S j)) := fun _ _ hn =>
    Set.disjoint_singleton.mpr
      ((H.energyLevel_strictMono (by decide) hk.ne').injective.ne hn)
  have hm : μ (Set.Iio 0) = ∑' n, μ (S n) := by
    rw [measure_congr (bound_ae H hk x), ← Set.iUnion_singleton_eq_range]
    exact measure_iUnion hs fun _ => measurableSet_singleton _
  have he (n : ℕ) : (μ (S n)).toReal = ‖levelFilter H n x‖ ^ 2 := by
    unfold μ S energyMeasure
    rw [PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq
      _ _ _ (measurableSet_singleton _), ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  have hf : ∑' n, μ (S n) ≠ ⊤ := hm ▸ measure_ne_top μ (Set.Iio 0)
  change HasSum _ (μ (Set.Iio 0)).toReal
  rw [hm, ENNReal.tsum_toReal_eq (fun n => measure_ne_top μ (S n))]
  simpa only [he] using ENNReal.hasSum_toReal hf

/-- A detector whose acceptance set is a single nonnegative energy has zero weight, for every initial state. -/
theorem singleton_zero (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) {E : ℝ} (hE : 0 ≤ E) :
    energyMeasure H x {E} = 0 := by
  apply (Spectral.diagonal_zero_iff _ (closure_self_adjoint H) (measurableSet_singleton E) x).mpr
  rw [Spectral.event_eq_zero_of_not_eigenvalue _ _ E (not_eigenvalue H hk hE)]
  rfl

theorem continuum_null_singletons (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    NullSingletonClass ((energyMeasure H x).restrict (Set.Ici 0)) := by
  constructor
  intro E
  rw [Measure.restrict_apply (measurableSet_singleton E)]
  by_cases h : 0 ≤ E
  · exact measure_mono_null Set.inter_subset_left (singleton_zero H hk x h)
  · rw [Set.singleton_inter_of_notMem (show E ∉ Set.Ici 0 from h), measure_empty]

theorem continuum_countable_zero (hk : 0 < H.k) (x : SpaceDHilbertSpace 3)
    {s : Set ℝ} (hs : s.Countable) (hn : s ⊆ Set.Ici 0) : energyMeasure H x s = 0 := by
  have := continuum_null_singletons H hk x
  rw [← Measure.restrict_eq_self _ hn]
  exact hs.measure_zero _

/-- At every nonnegative energy and every resolution, the window can be
certain even though the center has zero probability for that same state. -/
theorem continuum_window (hk : 0 < H.k) {E R : ℝ} (hE : 0 ≤ E) (hR : 0 < R) :
    ∃ x : (hamiltonian H).domain, ‖(x : SpaceDHilbertSpace 3)‖ = 1 ∧
      energyMeasure H x (Metric.ball E R) = 1 ∧ energyMeasure H x {E} = 0 ∧
      ‖hamiltonian H x - (E : ℂ) • (x : SpaceDHilbertSpace 3)‖ ≤ R := by
  obtain ⟨x,hn,hs,hr⟩ := Spectral.prepare_window _ (closure_self_adjoint H)
    (nonnegative_spectrum H hE) hR
  exact ⟨x,hn,hs,singleton_zero H hk x hE,hr⟩

end QM.Coulomb
