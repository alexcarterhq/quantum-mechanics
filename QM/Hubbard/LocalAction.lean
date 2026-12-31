module

public import QM.Hubbard.LocalSpin
public import QM.Hubbard.Commutator

/-!
# Local spin gates and measurements on full fermionic Fock space

The spin representation is nonunital. For a unitary gate we extend
its action by the identity on the local empty and doubly occupied states.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem localUnit_spin (p : ι) (i j : Fin 2) (A : Bell.Local) :
    localUnit p i j * localSpin p A = ∑ l, A j l • localUnit p i l := by
  rw [localSpin, lift_eq, Finset.mul_sum, Finset.sum_eq_single j]
  · simp only [Finset.mul_sum, mul_scale, localUnit_mul, ite_true]
  · intro k _ hk
    simp only [Finset.mul_sum, mul_scale, localUnit_mul, ite_eq_right hk.symm, scale_zero, Finset.sum_const_zero]
  · simp

theorem localSpin_mul (p : ι) (A B : Bell.Local) :
    localSpin p A * localSpin p B = localSpin p (A * B) := by
  conv_lhs => lhs; rw [localSpin, lift_eq]
  simp only [Finset.sum_mul, scale_mul, localUnit_spin]
  apply ContinuousLinearMap.ext
  intro x
  simp only [localSpin, lift_eq, _root_.sum_apply,
    smul_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

theorem localSpin_projection (p : ι) {A : Bell.Local} (h : IsStarProjection A) :
    IsStarProjection (localSpin p A) := by
  rw [isStarProjection_iff', localSpin_mul, localSpin_star, h.isIdempotentElem.eq,
    h.isSelfAdjoint.star_eq]
  exact ⟨rfl,rfl⟩

theorem localSpin_one (p : ι) :
    localSpin p 1 = occupation (up p) + occupation (down p) - doublon p - doublon p := by
  rw [localSpin, lift_eq]
  simp [Fin.sum_univ_two, localUnit, flip_projection (up_ne_down p p),
    flip_projection (down_ne_up p p), zero_scale, doublon,
    (occupation_commute (down p) (up p)).eq]
  abel

theorem localSpin_one_ket (p : ι) (s : Finset (Mode ι)) :
    localSpin p 1 (ket s) = if up p ∈ s ↔ down p ∈ s then 0 else ket s := by
  rw [localSpin_one, sub_apply, sub_apply, add_apply, occupation_ket, occupation_ket, doublon_ket]
  by_cases hu : up p ∈ s <;> by_cases hd : down p ∈ s <;> simp [hu,hd]

theorem localSpin_inactive (p : ι) (A : Bell.Local) {s : Finset (Mode ι)}
    (hs : up p ∈ s ↔ down p ∈ s) : localSpin p A (ket s) = 0 := by
  have h : localSpin p A * localSpin p 1 = localSpin p A := by
    rw [localSpin_mul, mul_one]
  rw [← h, mul_apply_eq_comp, localSpin_one_ket, ite_eq_left hs, map_zero]

def onsite (p : ι) (A : Bell.Local) : Observable ι := localSpin p A + (1 - localSpin p 1)

theorem onsite_inactive (p : ι) (A : Bell.Local) {s : Finset (Mode ι)}
    (hs : up p ∈ s ↔ down p ∈ s) : onsite p A (ket s) = ket s := by
  rw [onsite, add_apply, sub_apply, localSpin_inactive _ _ hs, localSpin_inactive _ _ hs,
    zero_add, sub_zero]
  rfl

theorem onsite_one (p : ι) : onsite p 1 = 1 := by
  rw [onsite]
  abel

theorem onsite_star (p : ι) (A : Bell.Local) : star (onsite p A) = onsite p (star A) := by
  rw [onsite, adjoint_add, adjoint_sub, localSpin_star, localSpin_star, star_one, star_one, onsite]

theorem onsite_mul (p : ι) (A B : Bell.Local) : onsite p A * onsite p B = onsite p (A*B) := by
  simp only [onsite, add_mul, mul_add, sub_mul, mul_sub, localSpin_mul, one_mul, mul_one]
  abel

theorem onsite_unitary (p : ι) {A : Bell.Local} (h : A ∈ unitary Bell.Local) :
    onsite p A ∈ unitary (Observable ι) := by
  rw [Unitary.mem_iff] at h ⊢
  rw [onsite_star, onsite_mul, onsite_mul, h.1, h.2, onsite_one]
  exact ⟨rfl,rfl⟩

theorem onsite_commute {p q : ι} (hpq : p ≠ q) (A B : Bell.Local) :
    Commute (onsite p A) (onsite q B) := by
  have h (C : Bell.Local) : Commute (localSpin p C) (onsite q B) :=
    (localSpin_commute hpq C B).add_right
      ((Commute.one_right _).sub_right (localSpin_commute hpq C 1))
  exact (h A).add_left ((Commute.one_left _).sub_left (h 1))

theorem onsite_number (p : ι) (A : Bell.Local) :
    Commute (number (Mode ι)) (onsite p A) :=
  (localSpin_number p A).add_right ((Commute.one_right _).sub_right (localSpin_number p 1))

end QM.Hubbard
end
