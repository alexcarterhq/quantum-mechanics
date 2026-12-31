module

public import QM.Fermion

/-!
# Two-body matrix elements on finite CAR Fock space

The argument order (i,j,k,l) means creation of i,j and annihilation
of k,l, so the operator product ends in aₗ aₖ. Normal ordering gives
a product of transfers minus the one-index contraction.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {M : Type*} [Fintype M]

theorem neg_mul_op (P Q : Op M) : (-P) * Q = -(P * Q) :=
  ContinuousLinearMap.ext fun _ => rfl

theorem mul_neg_op (P Q : Op M) : P * (-Q) = -(P * Q) :=
  ContinuousLinearMap.ext fun x => map_neg P (Q x)

variable [LinearOrder M]

def quartic (i j k l : M) : Op M :=
  create i * create j * (annihilate l * annihilate k)

theorem quartic_adjoint (i j k l : M) :
    star (quartic i j k l) = quartic k l i j := by
  simp only [quartic, star_mul, star_create, star_annihilate]

theorem quartic_exchange_left (i j k l : M) :
    quartic i j k l = -quartic j i k l := by
  rw [quartic, quartic, eq_neg_of_add_eq_zero_left (car_create i j), neg_mul_op]

theorem quartic_exchange_right (i j k l : M) :
    quartic i j k l = -quartic i j l k := by
  rw [quartic, quartic, eq_neg_of_add_eq_zero_left (car_annihilate l k), mul_neg_op]

@[simp] theorem quartic_repeat_left (i k l : M) : quartic i i k l = 0 := by
  rw [quartic, create_square, zero_mul]

@[simp] theorem quartic_repeat_right (i j k : M) : quartic i j k k = 0 := by
  rw [quartic, annihilate_square, mul_zero]

theorem transfer_product (i j k l : M) :
    transfer i k * transfer j l =
      quartic i j k l + if k = j then transfer i l else 0 := by
  rw [transfer, transfer, ← mul_assoc, mul_assoc (create i), eq_sub_of_add_eq (car_mixed k j),
    mul_sub, sub_mul, ← mul_assoc (create i) (create j), mul_assoc (create i * create j),
    eq_neg_of_add_eq_zero_left (car_annihilate k l), mul_neg_op, sub_neg_eq_add, add_comm]
  by_cases h : k = j <;> simp [h, quartic, transfer]

theorem transfer_commutator (i j k l : M) :
    transfer i k * transfer j l - transfer j l * transfer i k =
      (if k = j then transfer i l else 0) - if l = i then transfer j k else 0 := by
  rw [transfer_product, transfer_product, quartic_exchange_left j i l k,
    quartic_exchange_right i j l k, neg_neg, add_sub_add_left_eq_sub]

theorem quartic_ordered (i j k l : M) :
    quartic i j k l = transfer i k * transfer j l - if k = j then transfer i l else 0 := by
  rw [transfer_product, add_sub_cancel_right]

theorem quartic_density {i j : M} (h : i ≠ j) :
    quartic i j i j = occupation i * occupation j := by
  rw [quartic_ordered, ite_eq_right h, sub_zero, transfer_self, transfer_self]

theorem number_quartic (i j k l : M) : Commute (number M) (quartic i j k l) := by
  rw [quartic_ordered]
  refine ((number_transfer i k).mul_right (number_transfer j l)).sub_right ?_
  split
  · exact number_transfer i l
  exact Commute.zero_right _

@[simp] theorem quartic_vacuum (i j k l : M) :
    quartic i j k l (vacuum M) = 0 := by
  simp [quartic, mul_apply_eq_comp]

end QM.Hubbard
end
