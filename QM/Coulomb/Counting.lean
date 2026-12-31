module

public import QM.Coulomb.Recurrence
public import QM.Spectral.Bands

/-!
# Exact spectral counting for atomic hydrogen

The cutoff through principal number N has range dimension
N(N+1)(2N+1)/6. This counts orbital states with multiplicity, excluding spin.
The projection can equivalently be defined by an upper energy threshold.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory

variable (H : HydrogenAtom 3)

/-- The energies of levels with physical principal number at most N. -/
def lowerLevels (N : ℕ) : Set ℝ :=
  ⋃ i ∈ Finset.range N, {H.energyLevel i}

theorem mem_lowerLevels {N : ℕ} {e : ℝ} :
    e ∈ lowerLevels H N ↔ ∃ i < N, e = H.energyLevel i := by
  simp [lowerLevels]

theorem lowerLevels_measurable (N : ℕ) : MeasurableSet (lowerLevels H N) :=
  (Finset.range N).measurableSet_biUnion fun _ _ => measurableSet_singleton _

theorem lowerLevels_succ (n : ℕ) :
    lowerLevels H (n+1) = lowerLevels H n ∪ {H.energyLevel n} := by
  ext e
  simp only [mem_lowerLevels, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hl
    · exact .inr he
    · exact .inl ⟨i,hl,he⟩
  · rintro (⟨i,hi,he⟩ | he)
    · exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
    · exact ⟨n,Nat.lt_succ_self _,he⟩

theorem partialBound_event (hk : 0 < H.k) (N : ℕ) :
    partialBound H N = energyFilter H (lowerLevels H N) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [partialBound_apply]
  have hd : (Finset.range N : Set ℕ).PairwiseDisjoint (fun i => ({H.energyLevel i} : Set ℝ)) :=
    fun _ _ _ _ hn => level_disjoint H hk hn
  exact (Spectral.event_biUnion _ (closure_self_adjoint H) _ hd
    (fun _ _ => measurableSet_singleton _) x).symm

/-- A strict threshold at the next Bohr level works even for N = 0. -/
theorem partialBound_lt (hk : 0 < H.k) (N : ℕ) :
    partialBound H N = energyFilter H (Set.Iio (H.energyLevel N)) := by
  rw [partialBound_event H hk]
  apply Spectral.event_eq_of_spectrum _ (closure_self_adjoint H)
    (lowerLevels_measurable H _) measurableSet_Iio
  intro e he
  rw [mem_lowerLevels, Set.mem_Iio]
  have hmono := H.energyLevel_strictMono (by decide) hk.ne'
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hmono hi
  · intro h
    obtain ⟨i,rfl⟩ := ((spectrum_iff H hk).mp he).resolve_right
      (not_le.mpr (h.trans (energy_negative H hk N)))
    exact ⟨i,hmono.lt_iff_lt.mp h,rfl⟩

theorem partialBound_le (hk : 0 < H.k) (n : ℕ) :
    partialBound H (n+1) = energyFilter H (Set.Iic (H.energyLevel n)) := by
  rw [partialBound_event H hk]
  apply Spectral.event_eq_of_spectrum _ (closure_self_adjoint H)
    (lowerLevels_measurable H _) measurableSet_Iic
  intro e he
  rw [mem_lowerLevels, Set.mem_Iic]
  have hmono := H.energyLevel_strictMono (by decide) hk.ne'
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hmono.monotone (Nat.lt_succ_iff.mp hi)
  · intro h
    obtain ⟨i,rfl⟩ := ((spectrum_iff H hk).mp he).resolve_right
      (not_le.mpr (h.trans_lt (energy_negative H hk n)))
    exact ⟨i,Nat.lt_succ_iff.mpr (hmono.le_iff_le.mp h),rfl⟩

abbrev lowerSpace (N : ℕ) := (partialBound H N).toLinearMap.range

theorem lowerSpace_succ (hk : 0 < H.k) (n : ℕ) :
    lowerSpace H (n+1) = lowerSpace H n ⊔ eigenspace H (H.energyLevel n) := by
  unfold lowerSpace
  rw [partialBound_event H hk, partialBound_event H hk, lowerLevels_succ, ← level_range H]
  exact Spectral.band_union _ (closure_self_adjoint H) (lowerLevels_measurable H _)
    (measurableSet_singleton _)

theorem lowerSpace_disjoint (hk : 0 < H.k) (n : ℕ) :
    Disjoint (lowerSpace H n) (eigenspace H (H.energyLevel n)) := by
  unfold lowerSpace
  rw [partialBound_lt H hk, ← level_range H]
  exact Spectral.band_disjoint _ (closure_self_adjoint H) measurableSet_Iio
    (measurableSet_singleton _) (Set.disjoint_singleton_right.mpr (lt_irrefl _))

theorem lowerSpace_zero : lowerSpace H 0 = ⊥ := by
  simp [lowerSpace, partialBound]

theorem lowerSpace_finite (hk : 0 < H.k) (N : ℕ) : FiniteDimensional ℂ (lowerSpace H N) := by
  induction N with
  | zero => rw [lowerSpace_zero]; infer_instance
  | succ n ih =>
    rw [lowerSpace_succ H hk]
    have := eigenspace_finite H hk n
    infer_instance

theorem lowerSpace_increment (hk : 0 < H.k) (n : ℕ) :
    Module.finrank ℂ (lowerSpace H (n+1)) =
      Module.finrank ℂ (lowerSpace H n) + (n+1)^2 := by
  have := eigenspace_finite H hk n
  have := lowerSpace_finite H hk n
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (lowerSpace H n)
    (eigenspace H (H.energyLevel n))
  rw [← lowerSpace_succ H hk, (lowerSpace_disjoint H hk n).eq_bot, multiplicity H hk] at hh
  simpa using hh

theorem lowerSpace_count_mul (hk : 0 < H.k) (N : ℕ) :
    6 * Module.finrank ℂ (lowerSpace H N) = N * (N+1) * (2*N+1) := by
  induction N with
  | zero => rw [lowerSpace_zero]; simp
  | succ n ih =>
    rw [lowerSpace_increment H hk, mul_add, ih]
    ring

theorem lowerSpace_count (hk : 0 < H.k) (N : ℕ) :
    Module.finrank ℂ (lowerSpace H N) = N * (N+1) * (2*N+1) / 6 := by
  rw [← lowerSpace_count_mul H hk, Nat.mul_div_cancel_left _ (by decide)]

/-- Count every orbital with energy strictly below the next Bohr level. -/
theorem counting_function (hk : 0 < H.k) (N : ℕ) :
    Module.finrank ℂ (energyFilter H (Set.Iio (H.energyLevel N))).toLinearMap.range =
      N * (N+1) * (2*N+1) / 6 := by
  rw [← partialBound_lt H hk]
  exact lowerSpace_count H hk N

end QM.Coulomb
