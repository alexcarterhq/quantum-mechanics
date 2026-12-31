module

public import QM.Fermion.Orbital
public import QM.Identical

/-!
# The overlap determinant from creation operators

Moving an annihilator across a product of creators yields the alternating
sum of all single contractions. Taking the inner product with a second
string gives exactly the Laplace expansion of the overlap determinant.
This relates the Fock states to the normalized first-quantized convention.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ}

/-- Product of orbital creation operators applied to the vacuum.
The leftmost operator corresponds to the first orbital. -/
def slater : {n : ℕ} → (Fin n → ι → ℂ) → Space ι
  | 0, _ => vacuum ι
  | n + 1, u => creator (u 0) (slater (fun j : Fin n => u j.succ))

@[simp] theorem slater_zero (u : Fin 0 → ι → ℂ) : slater u = vacuum ι := rfl

theorem slater_succ (u : Fin (n + 1) → ι → ℂ) :
    slater u = creator (u 0) (slater (fun j : Fin n => u j.succ)) := rfl

theorem slater_number (u : Fin n → ι → ℂ) :
    number ι (slater u) = (n : ℂ) • slater u := by
  induction n with
  | zero => simp [vacuum, number_ket]
  | succ n ih =>
    rw [slater_succ, number_creator, ih, map_smul, Nat.cast_succ, add_smul, one_smul]

private theorem minor_succ (v : Fin (n + 2) → ι → ℂ) (j : Fin (n + 1)) :
    slater (fun i : Fin (n + 1) => v (j.succ.succAbove i)) =
      creator (v 0) (slater (fun i : Fin n => v (j.succAbove i).succ)) := by
  rw [slater_succ, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)]
  simp only [Fin.succ_succAbove_succ]

/-- Remove one orbital in all possible positions with its permutation sign. -/
theorem slater_contraction (u : ι → ℂ) (v : Fin (n + 1) → ι → ℂ) :
    annihilator u (slater v) =
      ∑ j : Fin (n + 1), ((-1 : ℂ) ^ j.val * (∑ i, conj (u i) * v j i)) •
        slater (fun l : Fin n => v (j.succAbove l)) := by
  induction n with
  | zero =>
    rw [slater_succ, eq_sub_of_add_eq (orbital_car u (v 0) _)]
    simp
  | succ n ih =>
    rw [slater_succ, eq_sub_of_add_eq (orbital_car u (v 0) _), Fin.sum_univ_succ,
      Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul, ih, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, minor_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul]

theorem slater_overlap (u v : Fin n → ι → ℂ) :
    ⟪slater u, slater v⟫_ℂ = (Identical.overlap u v).det := by
  induction n with
  | zero =>
    rw [slater_zero, slater_zero, Matrix.det_isEmpty, inner_self_eq_norm_sq_to_K, vacuum, norm_ket]
    simp
  | succ n ih =>
    rw [slater_succ u, creator_pairing, slater_contraction, inner_sum, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right, ih]
    rfl

/-- The two descriptions have the same overlaps, including their phases. -/
theorem slater_first_quantized (u v : Fin n → ι → ℂ) :
    ⟪slater u, slater v⟫_ℂ =
      ⟪Identical.fermionState u, Identical.fermionState v⟫_ℂ := by
  rw [slater_overlap, ← Identical.slater_overlap, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem slater_norm (u : Fin n → ι → ℂ) :
    ‖slater u‖ = ‖Identical.fermionState u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (slater u)).symm.trans
    ((congrArg Complex.re (slater_first_quantized u u)).trans
      (inner_self_eq_norm_sq (𝕜 := ℂ) _))

theorem slater_normalized (u : Fin n → ι → ℂ) (hu : Identical.overlap u u = 1) :
    ‖slater u‖ = 1 :=
  (slater_norm u).trans (Identical.fermionState_unit u hu)

theorem slater_repeated (u : Fin n → ι → ℂ) {i j : Fin n} (hij : i ≠ j)
    (hu : u i = u j) : slater u = 0 := by
  rw [← norm_eq_zero, slater_norm, Identical.fermionState, Identical.repeated_orbitals u hij hu]
  exact norm_zero

end QM.Fermion
end
