module

public import QM.Hubbard.Kernel
public import QM.Bell
import Mathlib.Tactic.FinCases

/-!
# Local spin matrix units on a finite spinful CAR lattice

Each acts on singly occupied sites and vanishes on the vacuum and
pair states there. Operators at distinct sites commute.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

section Orbital

variable {M : Type*} [Fintype M] [LinearOrder M] {i j : M}

theorem flip_sq (h : i ≠ j) : transfer i j * transfer i j = 0 := by
  rw [transfer_product, quartic_repeat_left, ite_eq_right h.symm, zero_add]

theorem flip_projection (h : i ≠ j) :
    transfer i j * transfer j i = occupation i - occupation i * occupation j := by
  rw [transfer_product, quartic_exchange_right, quartic_density h,
    ite_eq_left rfl, transfer_self, add_comm, sub_eq_add_neg]

theorem flip_triple (h : i ≠ j) :
    transfer i j * transfer j i * transfer i j = transfer i j := by
  have h₁ : occupation i * transfer i j = transfer i j := by
    rw [transfer, ← mul_assoc, occupied_after_creation]
  have h₂ : occupation j * transfer i j = 0 := by
    rw [← transfer_self, transfer_product, quartic_repeat_right, ite_eq_right h.symm, zero_add]
  rw [flip_projection h, sub_mul, h₁, mul_assoc, h₂, mul_zero, sub_zero]

theorem flip_twice_right (h : i ≠ j) (A : Op M) : A * transfer i j * transfer i j = 0 := by
  rw [mul_assoc, flip_sq h, mul_zero]

end Orbital

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def localUnit (p : ι) (i j : Fin 2) : Observable ι :=
  let R := transfer (up p) (down p)
  let L := transfer (down p) (up p)
  !![R*L, R; L, L*R] i j

theorem localUnit_star (p : ι) (i j : Fin 2) : star (localUnit p i j) = localUnit p j i := by
  fin_cases i <;> fin_cases j <;> simp [localUnit, star_mul, transfer_adjoint]

theorem localUnit_mul (p : ι) (i j k l : Fin 2) :
    localUnit p i j * localUnit p k l = if j = k then localUnit p i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [localUnit, ← mul_assoc,
      flip_sq (up_ne_down p p), flip_sq (down_ne_up p p),
      flip_triple (up_ne_down p p), flip_triple (down_ne_up p p),
      flip_twice_right (up_ne_down p p), flip_twice_right (down_ne_up p p)]

theorem localUnit_commute_right {p : ι} {X : Observable ι}
    (hu : Commute X (transfer (up p) (down p))) (hd : Commute X (transfer (down p) (up p)))
    (i j : Fin 2) : Commute X (localUnit p i j) := by
  fin_cases i <;> fin_cases j
  · exact hu.mul_right hd
  · exact hu
  · exact hd
  exact hd.mul_right hu

theorem localUnit_commute {p q : ι} (hpq : p ≠ q) (i j k l : Fin 2) :
    Commute (localUnit p i j) (localUnit q k l) := by
  have h (σ τ α β : Bool) :
      Commute (transfer (label p σ) (label p τ)) (transfer (label q α) (label q β)) := by
    rw [Commute, SemiconjBy, ← sub_eq_zero, transfer_commutator]
    simp [hpq, hpq.symm]
  have hr (σ τ : Bool) : Commute (transfer (label p σ) (label p τ)) (localUnit q k l) :=
    localUnit_commute_right (h _ _ false true) (h _ _ true false) _ _
  exact (localUnit_commute_right (hr false true).symm (hr true false).symm i j).symm

theorem localUnit_number (p : ι) (i j : Fin 2) :
    Commute (number (Mode ι)) (localUnit p i j) :=
  localUnit_commute_right (number_transfer _ _) (number_transfer _ _) _ _

/-- Spin operator on the single-occupancy block, zero on the other local states. -/
def localSpin (p : ι) : Bell.Local →ₗ[ℂ] Observable ι := lift (localUnit p)

theorem localSpin_star (p : ι) (A : Bell.Local) :
    star (localSpin p A) = localSpin p (star A) := lift_adjoint (localUnit_star p) A

theorem localSpin_commute {p q : ι} (hpq : p ≠ q) (A B : Bell.Local) :
    Commute (localSpin p A) (localSpin q B) := by
  refine lift_commute (fun k l => Commute.symm ?_) B
  exact lift_commute (fun i j => localUnit_commute hpq.symm k l i j) A

theorem localSpin_number (p : ι) (A : Bell.Local) :
    Commute (number (Mode ι)) (localSpin p A) := lift_commute (localUnit_number p) A

end QM.Hubbard
end
