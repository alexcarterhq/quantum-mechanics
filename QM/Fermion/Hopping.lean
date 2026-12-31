module

public import QM.Fermion.Number

/-!
# Number-conserving hopping

A transfer from j to i first removes the particle from j, then creates
one at i. The Hermitian sum of the two directions annihilates configurations
with equal occupations at the endpoints and exchanges configurations with
exactly one occupied endpoint.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def transfer (i j : ι) : Op ι := create i * annihilate j

def hopping (i j : ι) : Op ι := transfer i j + transfer j i

@[simp] theorem transfer_self (i : ι) : transfer i i = occupation i := rfl

theorem transfer_adjoint (i j : ι) : star (transfer i j) = transfer j i := by
  rw [transfer, star_mul, star_create, star_annihilate, transfer]

theorem hopping_comm (i j : ι) : hopping i j = hopping j i := add_comm _ _

theorem hopping_selfAdjoint (i j : ι) : IsSelfAdjoint (hopping i j) := by
  rw [isSelfAdjoint_iff, hopping, ContinuousLinearMap.star_eq_adjoint, map_add,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    transfer_adjoint, transfer_adjoint, add_comm]

theorem number_transfer (i j : ι) : Commute (number ι) (transfer i j) := by
  change number ι * (create i * annihilate j) = create i * annihilate j * number ι
  have hn : create i * (-annihilate j) = -(create i * annihilate j) :=
    ContinuousLinearMap.ext fun v => map_neg (create i) (annihilate j v)
  rw [← mul_assoc, sub_eq_iff_eq_add.mp (number_create i), add_mul,
    mul_assoc (create i) (number ι), sub_eq_iff_eq_add.mp (number_annihilate j),
    mul_add, hn, ← mul_assoc, add_neg_cancel_left]

theorem number_hopping (i j : ι) : Commute (number ι) (hopping i j) :=
  (number_transfer i j).add_right (number_transfer j i)

theorem transfer_blocked {s : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∈ s) :
    transfer i j (ket s) = 0 := by
  change create i (annihilate j (ket s)) = 0
  by_cases hj : j ∈ s
  · rw [annihilate_of_mem hj, map_smul, create_of_mem (Finset.mem_erase.mpr ⟨hij, hi⟩), smul_zero]
  · rw [annihilate_of_notMem hj, map_zero]

theorem hopping_full {s : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) :
    hopping i j (ket s) = 0 := by
  rw [hopping, add_apply, transfer_blocked hij hi, transfer_blocked hij.symm hj, zero_add]

theorem hopping_empty {s : Finset ι} {i j : ι} (hi : i ∉ s) (hj : j ∉ s) :
    hopping i j (ket s) = 0 := by
  rw [hopping, add_apply, transfer, transfer, mul_apply_eq_comp, mul_apply_eq_comp,
    annihilate_of_notMem hi, annihilate_of_notMem hj, map_zero, map_zero, zero_add]

/-- All spectator modes are arbitrary. Their occupations can change the
sign of a tunneling amplitude. -/
theorem hopping_single {s : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    hopping i j (ket (insert i s)) = (sign i s * sign j s) • ket (insert j s) := by
  have he : sign i (insert i s) = sign i s := by rw [sign_insert hi, ite_eq_right (lt_irrefl i)]
  rw [hopping, add_apply, transfer_blocked hij (Finset.mem_insert_self _ _), zero_add,
    transfer, mul_apply_eq_comp, annihilate_of_mem (Finset.mem_insert_self _ _),
    Finset.erase_insert hi, he, map_smul, create_of_notMem hj, smul_smul]

theorem hopping_single_twice {s : Finset ι} {i j : ι} (hij : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) :
    hopping i j (hopping i j (ket (insert i s))) = ket (insert i s) := by
  rw [hopping_single hij hi hj, map_smul, hopping_comm i j, hopping_single hij.symm hj hi,
    smul_smul, mul_comm (sign j s), mul_mul_mul_comm, sign_square, sign_square, one_mul, one_smul]

theorem hopping_twice {i j : ι} (hij : i ≠ j) (s : Finset ι) :
    hopping i j (hopping i j (ket s)) =
      if filled i s = filled j s then 0 else ket s := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [filled, hi, hj, hopping_full hij hi hj]
    · have h := hopping_single_twice hij (Finset.notMem_erase i s)
        (fun h => hj (Finset.mem_of_mem_erase h))
      simpa [filled, hi, hj, Finset.insert_erase hi] using h
  · by_cases hj : j ∈ s
    · have h := hopping_single_twice hij.symm (Finset.notMem_erase j s)
        (fun h => hi (Finset.mem_of_mem_erase h))
      rw [hopping_comm i j]
      simpa [filled, hi, hj, Finset.insert_erase hj] using h
    · simp [filled, hi, hj, hopping_empty hi hj]

/-- The square projects onto configurations with exactly one occupied endpoint. -/
theorem hopping_square {i j : ι} (hij : i ≠ j) :
    hopping i j * hopping i j =
      diagonal (fun s => if filled i s = filled j s then 0 else 1) := by
  apply op_ext
  intro s
  rw [mul_apply_eq_comp, hopping_twice hij, diagonal_ket]
  by_cases h : filled i s = filled j s <;> simp [h]

theorem hopping_cubic {i j : ι} (hij : i ≠ j) :
    hopping i j * (hopping i j * hopping i j) = hopping i j := by
  apply op_ext
  intro s
  change hopping i j (hopping i j (hopping i j (ket s))) = _
  rw [hopping_twice hij]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [filled, hi, hj, hopping_full hij hi hj]
    · simp [filled, hi, hj]
  · by_cases hj : j ∈ s
    · simp [filled, hi, hj]
    · simp [filled, hi, hj, hopping_empty hi hj]

theorem hopping_square_projection {i j : ι} (hij : i ≠ j) :
    IsStarProjection (hopping i j * hopping i j) := by
  rw [isStarProjection_iff', mul_assoc (hopping i j), hopping_cubic hij, star_mul,
    (hopping_selfAdjoint i j).star_eq]
  exact ⟨rfl, rfl⟩

end QM.Fermion
end
