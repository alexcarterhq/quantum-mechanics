module

public import QM.Fermion.Measurement

/-!
# Total particle number and its spectral measurement

The number operator is the sum of the commuting mode occupancies.
Its spectral projections group configurations by their cardinality.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open scoped InnerProductSpace

abbrev Count (ι : Type*) [Fintype ι] := Fin (Fintype.card ι + 1)

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def count (s : Finset ι) : Count ι := ⟨s.card, Nat.lt_succ_of_le s.card_le_univ⟩

def number (ι : Type*) [LinearOrder ι] [Fintype ι] : Op ι := diagonal (fun s => (s.card : ℝ))

theorem number_selfAdjoint (ι : Type*) [LinearOrder ι] [Fintype ι] :
    IsSelfAdjoint (number ι) := diagonal_selfAdjoint _

theorem number_ket (s : Finset ι) : number ι (ket s) = (s.card : ℂ) • ket s := by
  rw [number, diagonal_ket, Complex.ofReal_natCast]

theorem number_apply (ψ : Space ι) (s : Finset ι) : number ι ψ s = (s.card : ℂ) * ψ s := by
  rw [number, diagonal_apply, Complex.ofReal_natCast]

theorem number_eq_sum (ι : Type*) [LinearOrder ι] [Fintype ι] :
    number ι = ∑ i : ι, occupation i := by
  apply op_ext
  intro s
  rw [number_ket, _root_.sum_apply]
  have h : ∑ i : ι, (if i ∈ s then (1 : ℂ) else 0) = (s.card : ℂ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← h, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [occupation_ket, hi]

theorem number_mean (ψ : Space ι) :
    ⟪ψ, number ι ψ⟫_ℂ = ((∑ i : ι, Projective.weight (occupation i) ψ : ℝ) : ℂ) := by
  rw [number_eq_sum, _root_.sum_apply, inner_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Projective.expectation (occupation_projection i) ψ

theorem number_eigenvalue_iff (ι : Type*) [LinearOrder ι] [Fintype ι] (z : ℂ) :
    (∃ ψ : Space ι, ψ ≠ 0 ∧ number ι ψ = z • ψ) ↔
      ∃ k : Count ι, z = (k.val : ℂ) := by
  constructor
  · rintro ⟨ψ, hn, he⟩
    have h : ∃ s, ψ s ≠ 0 := by
      by_contra! hz
      exact hn (PiLp.ext fun s => hz s)
    obtain ⟨s, hs⟩ := h
    have hv := congrArg (fun v : Space ι => v s) he
    change number ι ψ s = (z • ψ) s at hv
    rw [number_apply, PiLp.smul_apply, smul_eq_mul] at hv
    exact ⟨count s, mul_right_cancel₀ hs hv.symm⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨s, _, he⟩ := Finset.exists_subset_card_eq
      (show k.val ≤ (Finset.univ : Finset ι).card by
        rw [Finset.card_univ]
        exact Nat.lt_succ_iff.mp k.isLt)
    exact ⟨ket s, ket_ne_zero s, by rw [number_ket, he]⟩

theorem number_create (i : ι) :
    number ι * create i - create i * number ι = create i := by
  apply op_ext
  intro s
  change number ι (create i (ket s)) - create i (number ι (ket s)) = _
  rw [number_ket, map_smul]
  by_cases hi : i ∈ s
  · rw [create_of_mem hi, map_zero, smul_zero, sub_zero]
  · rw [create_of_notMem hi, map_smul, number_ket, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, smul_comm (sign i s), add_smul, one_smul,
      add_sub_cancel_left]

theorem number_annihilate (i : ι) :
    number ι * annihilate i - annihilate i * number ι = -(annihilate i) := by
  apply op_ext
  intro s
  change number ι (annihilate i (ket s)) - annihilate i (number ι (ket s)) =
    -(annihilate i (ket s))
  rw [number_ket, map_smul]
  by_cases hi : i ∈ s
  · rw [annihilate_of_mem hi, map_smul, number_ket, ← Finset.card_erase_add_one hi,
      Nat.cast_add, Nat.cast_one, smul_comm (sign i s), add_smul, one_smul,
      sub_add_cancel_left]
  · rw [annihilate_of_notMem hi, map_zero, smul_zero, sub_zero, neg_zero]

def sector (k : Count ι) : Op ι := diagonal fun s => if count s = k then 1 else 0

theorem sector_apply (k : Count ι) (ψ : Space ι) (s : Finset ι) :
    sector k ψ s = if count s = k then ψ s else 0 := by
  rw [sector, diagonal_apply]
  by_cases h : count s = k <;> simp [h]

theorem sector_ket (k : Count ι) (s : Finset ι) :
    sector k (ket s) = if count s = k then ket s else 0 := by
  rw [sector, diagonal_ket]
  by_cases h : count s = k <;> simp [h]

theorem sector_projection (k : Count ι) : IsStarProjection (sector k) := by
  rw [isStarProjection_iff']
  refine ⟨?_, (diagonal_selfAdjoint _).star_eq⟩
  apply op_ext
  intro s
  by_cases h : count s = k <;> simp [mul_apply_eq_comp, sector_ket, h]

theorem number_sector (k : Count ι) (ψ : Space ι) :
    number ι (sector k ψ) = (k.val : ℂ) • sector k ψ := by
  apply PiLp.ext
  intro s
  rw [number_apply, PiLp.smul_apply, smul_eq_mul, sector_apply]
  by_cases he : count s = k
  · subst k
    rfl
  · rw [ite_eq_right he, mul_zero, mul_zero]

def numberMeasurement (ι : Type*) [LinearOrder ι] [Fintype ι] :
    Projective.Family (Count ι) (Space ι) where
  event := sector
  projection := sector_projection
  orthogonal i j hij := by
    apply op_ext
    intro s
    by_cases h : count s = j
    · simp [mul_apply_eq_comp, sector_ket, h, Ne.symm hij]
    · simp [mul_apply_eq_comp, sector_ket, h]
  complete := by
    apply op_ext
    intro s
    rw [_root_.sum_apply]
    simp [sector_ket]

theorem number_spectral (ι : Type*) [LinearOrder ι] [Fintype ι] :
    number ι = ∑ k : Count ι, (k.val : ℂ) • sector k := by
  apply op_ext
  intro s
  rw [number_ket, _root_.sum_apply]
  rw [Finset.sum_eq_single (count s)]
  · rw [smul_apply, sector_ket, ite_eq_left rfl]
    rfl
  · intro k _ hk
    rw [smul_apply, sector_ket, ite_eq_right (Ne.symm hk), smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem sector_weight (k : Count ι) (ψ : Space ι) :
    Projective.weight (sector k) ψ = ∑ s : Finset ι, if count s = k then ‖ψ s‖ ^ 2 else 0 := by
  rw [Projective.weight, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : count s = k <;> simp [sector_apply, h]

theorem sector_probabilities (ψ : Space ι) (hψ : ‖ψ‖ = 1) :
    ∑ k : Count ι, Projective.weight (sector k) ψ = 1 :=
  (numberMeasurement ι).normalized hψ

theorem sector_certain (s : Finset ι) : Projective.weight (sector (count s)) (ket s) = 1 := by
  rw [Projective.weight, sector_ket, ite_eq_left rfl, norm_ket, one_pow]

end QM.Fermion
end
