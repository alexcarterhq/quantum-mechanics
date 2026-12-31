module

public import QM.Hubbard.Commutator
public import QM.Hubbard.Integrals
import Mathlib.Tactic.Abel

/-!
# The local pair operator

The creator adds an up and a down fermion at one site in that order
in the operator product. The commutator with the on-site interaction
counts one pair. The commutator with total number counts two fermions.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def pairCreate (p : ι) : Observable ι := create (up p) * create (down p)

def pairRemove (p : ι) : Observable ι := star (pairCreate p)

def charge (p : ι) : Observable ι := occupation (up p) + occupation (down p)

theorem pairRemove_eq (p : ι) :
    pairRemove p = annihilate (down p) * annihilate (up p) := by
  rw [pairRemove, pairCreate, star_mul, star_create, star_create]

theorem pair_projector (p : ι) : pairCreate p * pairRemove p = doublon p := by
  rw [pairCreate, pairRemove_eq, doublon_quartic, quartic]

theorem pair_norm (p : ι) (x : State ι) :
    ‖pairRemove p x‖ ^ 2 = Projective.weight (doublon p) x := by
  apply Complex.ofReal_injective
  rw [← Projective.expectation (doublon_projection p), ← pair_projector,
    mul_apply_eq_comp, pairRemove, ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

@[simp] theorem pairRemove_vacuum (p : ι) : pairRemove p (vacuum (Mode ι)) = 0 := by
  rw [pairRemove_eq, mul_apply_eq_comp, annihilate_vacuum, map_zero]

theorem create_pair_commute (i : Mode ι) (p : ι) : Commute (create i) (pairCreate p) := by
  change create i * pairCreate p = pairCreate p * create i
  rw [pairCreate, ← mul_assoc, eq_neg_of_add_eq_zero_left (car_create i (up p)),
    neg_mul_op, mul_assoc, eq_neg_of_add_eq_zero_left (car_create i (down p)),
    mul_neg_op, neg_neg, mul_assoc]

theorem pairs_commute (p q : ι) : Commute (pairCreate p) (pairCreate q) :=
  (create_pair_commute (up p) q).mul_left (create_pair_commute (down p) q)

theorem pair_square (p : ι) : pairCreate p * pairCreate p = 0 := by
  change create (up p) * create (down p) * pairCreate p = 0
  rw [mul_assoc, (create_pair_commute (down p) p).eq, ← mul_assoc, pairCreate,
    ← mul_assoc, create_square, zero_mul, zero_mul]

theorem number_pair (p : ι) :
    bracket (number (Mode ι)) (pairCreate p) = pairCreate p + pairCreate p := by
  rw [pairCreate, bracket_mul_right, bracket_number_create, bracket_number_create]

theorem up_pair (p q : ι) :
    bracket (occupation (up p)) (pairCreate q) = if p = q then pairCreate q else 0 := by
  rw [← transfer_self, pairCreate, bracket_mul_right, transfer_create, transfer_create]
  by_cases h : p = q <;> simp [up, down, h]

theorem down_pair (p q : ι) :
    bracket (occupation (down p)) (pairCreate q) = if p = q then pairCreate q else 0 := by
  rw [← transfer_self, pairCreate, bracket_mul_right, transfer_create, transfer_create]
  by_cases h : p = q <;> simp [up, down, h]

theorem doublon_pair (p q : ι) :
    bracket (doublon p) (pairCreate q) = if p = q then pairCreate q else 0 := by
  rw [doublon, bracket_mul_left, up_pair, down_pair]
  by_cases h : p = q
  · subst p
    rw [ite_eq_left rfl, pairCreate, ← mul_assoc, occupied_after_creation,
      occupation, ← mul_assoc, mul_assoc (create (up q)) (create (down q)), create_square,
      mul_zero, zero_mul, add_zero]
  rw [ite_eq_right h, mul_zero, zero_mul, zero_add]

theorem interaction_pair (p : ι) :
    bracket (interaction ι) (pairCreate p) = pairCreate p := by
  rw [interaction, bracket_sum_left]
  simp [doublon_pair]

private theorem ann_pair {M : Type*} [LinearOrder M] [Fintype M] (i a b : M) :
    bracket (annihilate i) (create a * create b) =
      (if i = a then create b else 0) - if i = b then create a else 0 := by
  rw [bracket, ← mul_assoc, eq_sub_of_add_eq (car_mixed i a), sub_mul,
    mul_assoc (create a), eq_sub_of_add_eq (car_mixed i b), mul_sub, ← mul_assoc]
  split_ifs <;> simp
  abel

theorem remove_create (p q : ι) :
    bracket (pairRemove p) (pairCreate q) = if p = q then 1 - charge p else 0 := by
  rw [pairRemove_eq, bracket_mul_left, pairCreate, ann_pair, ann_pair]
  by_cases h : p = q
  · subst q
    simp only [up_ne_down, down_ne_up, ite_eq_left, ite_false, sub_zero, zero_sub,
      neg_mul_op, vacancy, charge]
    change 1 - occupation (down p) + -occupation (up p) = _
    abel
  simp [h, up, down]

end QM.Hubbard
end
