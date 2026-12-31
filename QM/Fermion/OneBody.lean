module

public import QM.Fermion.Sector
public import QM.Fermion.Hopping
import Mathlib.Tactic.Abel

/-!
# Lifting a one-particle Hamiltonian to Fock space

The differential second quantization dΓ(A) is the sum of one creation and
one annihilation weighted by each matrix element Aᵢⱼ. The lift respects the
adjoint and commutators. Its restriction to one particle recovers A.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def dGamma (A : Matrix ι ι ℂ) : Op ι := ∑ i, ∑ j, A i j • transfer i j

theorem dGamma_apply (A : Matrix ι ι ℂ) (ψ : Space ι) :
    dGamma A ψ = ∑ i, ∑ j, A i j • transfer i j ψ := by
  simp only [dGamma, _root_.sum_apply, smul_apply]

theorem dGamma_adjoint (A : Matrix ι ι ℂ) :
    star (dGamma A) = dGamma (star A) := by
  rw [dGamma, ContinuousLinearMap.star_eq_adjoint, map_sum, dGamma, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, transfer_adjoint,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

theorem dGamma_selfAdjoint {A : Matrix ι ι ℂ} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (dGamma A) := by
  rw [isSelfAdjoint_iff, dGamma_adjoint, hA.star_eq]

theorem number_dGamma (A : Matrix ι ι ℂ) : Commute (number ι) (dGamma A) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change number ι (dGamma A ψ) = dGamma A (number ι ψ)
  simp_rw [dGamma_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun X : Op ι => A i j • X ψ) (number_transfer i j).eq

theorem dGamma_sector_conserved (h : Hbar) {A : Matrix ι ι ℂ} (hA : IsSelfAdjoint A)
    (k : Count ι) (ψ : Space ι) (t : ℝ) :
    Projective.weight (sector k) (Bounded.evolve h (dGamma A) t ψ) =
      Projective.weight (sector k) ψ :=
  sector_probability_conserved h _ (dGamma_selfAdjoint hA) (number_dGamma A) k ψ t

@[simp] theorem dGamma_vacuum (A : Matrix ι ι ℂ) : dGamma A (vacuum ι) = 0 := by
  simp [dGamma_apply, transfer, mul_apply_eq_comp]

theorem dGamma_identity : dGamma (1 : Matrix ι ι ℂ) = number ι := by
  apply op_ext
  intro s
  rw [dGamma_apply, number_eq_sum, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Matrix.one_apply_ne (Ne.symm hji), zero_smul]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem transfer_creator (i j : ι) (u : ι → ℂ) (ψ : Space ι) :
    transfer i j (creator u ψ) = creator u (transfer i j ψ) + u j • create i ψ := by
  have he := orbital_exchange (Pi.single i 1) u (annihilate j ψ)
  rw [creator_single] at he
  change create i (annihilate j (creator u ψ)) = creator u (create i (annihilate j ψ)) + _
  rw [eq_sub_of_add_eq (mode_orbital_car j u ψ), map_sub, he, map_smul, sub_neg_eq_add,
    add_comm]

theorem dGamma_creator (A : Matrix ι ι ℂ) (u : ι → ℂ) (ψ : Space ι) :
    dGamma A (creator u ψ) = creator u (dGamma A ψ) + creator (A.mulVec u) ψ := by
  rw [dGamma_apply, dGamma_apply, map_sum, creator_apply (A.mulVec u),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [transfer_creator, smul_add, map_smul, smul_smul]

theorem dGamma_oneParticle (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    dGamma A (creator u (vacuum ι)) = creator (A.mulVec u) (vacuum ι) := by
  rw [dGamma_creator, dGamma_vacuum, map_zero, zero_add]

theorem creator_vacuum_singleton (u : ι → ℂ) (i : ι) :
    creator u (vacuum ι) {i} = u i := by
  have he (ψ : Space ι) : inner ℂ (ket {i}) ψ = ψ {i} := by
    rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← he, creator_vacuum, inner_sum]
  simp [he, ket_apply]

theorem dGamma_singleton (A : Matrix ι ι ℂ) (i j : ι) :
    dGamma A (ket {j}) {i} = A i j := by
  rw [← create_vacuum, ← creator_single, dGamma_oneParticle, creator_vacuum_singleton,
    Matrix.mulVec_single_one]
  rfl

theorem dGamma_injective : Function.Injective (dGamma (ι := ι)) := by
  intro A B h
  ext i j
  rw [← dGamma_singleton A i j, h, dGamma_singleton]

theorem creator_sub (u v : ι → ℂ) (ψ : Space ι) :
    creator (u - v) ψ = creator u ψ - creator v ψ := by
  simp only [creator_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem commutator_creator (A B : Matrix ι ι ℂ) (u : ι → ℂ) (ψ : Space ι) :
    dGamma A (dGamma B (creator u ψ)) - dGamma B (dGamma A (creator u ψ)) =
      creator u (dGamma A (dGamma B ψ) - dGamma B (dGamma A ψ)) +
      creator ((A * B - B * A).mulVec u) ψ := by
  simp only [dGamma_creator, map_add, map_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    creator_sub]
  abel

theorem dGamma_commutator (A B : Matrix ι ι ℂ) :
    dGamma A * dGamma B - dGamma B * dGamma A = dGamma (A * B - B * A) := by
  have hp (l : List ι) :
      dGamma A (dGamma B (prepare l)) - dGamma B (dGamma A (prepare l)) =
        dGamma (A * B - B * A) (prepare l) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [prepare_cons, ← creator_single, commutator_creator, ih, dGamma_creator (A * B - B * A)]
  apply op_ext
  intro s
  obtain ⟨l, _, _, hl⟩ := prepare_basis s
  rw [← hl]
  exact hp l

end QM.Fermion
end
