module

public import QM.Thermal.Correlation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Normal ordering in the finite Fock representation

A product of creators is written in increasing list order. The annihilator
string is in reverse list order, so it is the adjoint. Moving one creator
through the string produces an alternating sum of contractions.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal.Fermi

open Fermion
open scoped Matrix ComplexConjugate

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ}

abbrev FockMatrix (ι : Type*) := Matrix (Finset ι) (Finset ι) ℂ

def creation (u : ι → ℂ) : FockMatrix ι := asMatrix (creator u)
def removal (u : ι → ℂ) : FockMatrix ι := asMatrix (annihilator u)

def creations : {n : ℕ} → (Fin n → ι → ℂ) → FockMatrix ι
  | 0, _ => 1
  | n + 1, u => creation (u 0) * creations (fun i : Fin n => u i.succ)

def removals : {n : ℕ} → (Fin n → ι → ℂ) → FockMatrix ι
  | 0, _ => 1
  | n + 1, u => removals (fun i : Fin n => u i.succ) * removal (u 0)

@[simp] theorem creations_zero (u : Fin 0 → ι → ℂ) : creations u = 1 := rfl
@[simp] theorem removals_zero (u : Fin 0 → ι → ℂ) : removals u = 1 := rfl

theorem creations_succ (u : Fin (n+1) → ι → ℂ) :
    creations u = creation (u 0) * creations (fun i : Fin n => u i.succ) := rfl

theorem removals_succ (u : Fin (n+1) → ι → ℂ) :
    removals u = removals (fun i : Fin n => u i.succ) * removal (u 0) := rfl

theorem creations_adjoint (u : Fin n → ι → ℂ) : star (creations u) = removals u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [creations_succ, removals_succ, star_mul, ih, creation, removal, ← map_star,
      creator_adjoint]

theorem creation_exchange (u v : ι → ℂ) :
    creation u * creation v = -(creation v * creation u) := by
  have he : creator u * creator v = -(creator v * creator u) :=
    ContinuousLinearMap.ext fun ψ => orbital_exchange u v ψ
  rw [creation, creation, ← map_mul, he, map_neg, map_mul]

theorem creation_sign (u : Fin n → ι → ℂ) (w : ι → ℂ) :
    creations u * creation w = (-1 : ℂ) ^ n • (creation w * creations u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [creations_succ, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
      creation_exchange, neg_mul, Matrix.mul_assoc, pow_succ, mul_neg_one, neg_smul, smul_neg]

def deletion (u : Fin (n+1) → ι → ℂ) (j : Fin (n+1)) : Fin n → ι → ℂ :=
  fun k => u (j.succAbove k)

theorem removals_delete_succ (v : Fin (n+2) → ι → ℂ) (j : Fin (n+1)) :
    removals (deletion v j.succ) =
      removals (deletion (fun i : Fin (n+1) => v i.succ) j) * removal (v 0) := by
  rw [removals_succ]
  simp only [deletion, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j),
    Fin.succ_succAbove_succ]
  rfl

def pairing (v u : ι → ℂ) : ℂ := ∑ i, conj (v i) * u i

theorem single_contraction (v u : ι → ℂ) :
    removal v * creation u = pairing v u • (1 : FockMatrix ι) - creation u * removal v := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact matrix_car u v

theorem removal_contractions (u : ι → ℂ) (v : Fin (n+1) → ι → ℂ) :
    removals v * creation u = (-1 : ℂ) ^ (n+1) • (creation u * removals v) +
      ∑ j : Fin (n+1), ((-1 : ℂ) ^ j.val * pairing (v j) u) • removals (deletion v j) := by
  induction n with
  | zero =>
    rw [removals_succ, removals_zero, Matrix.one_mul, single_contraction]
    simp [sub_eq_add_neg, add_comm]
  | succ n ih =>
    rw [removals_succ, Matrix.mul_assoc, single_contraction, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, ← Matrix.mul_assoc, ih, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_assoc, Finset.sum_mul]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
    have hm : (∑ j : Fin (n+1), ((-1 : ℂ) ^ j.val *
        pairing (v j.succ) u) • removals (deletion (fun i : Fin (n+1) => v i.succ) j) *
          removal (v 0)) =
        -(∑ j : Fin (n+1), ((-1 : ℂ) ^ j.succ.val * pairing (v j.succ) u) •
          removals (deletion v j.succ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.smul_mul, removals_delete_succ, Fin.val_succ, pow_succ, mul_neg_one,
        neg_mul, neg_smul, neg_neg]
    rw [hm, pow_succ (-1 : ℂ) (n+1), mul_neg_one, neg_smul]
    have hz : deletion v 0 = fun i : Fin (n+1) => v i.succ := by
      funext i
      change v ((0 : Fin (n+2)).succAbove i) = v i.succ
      rw [Fin.succAbove_zero]
    rw [hz]
    abel

theorem normal_anticommutator (u : ι → ℂ) (p : Fin n → ι → ℂ) (v : Fin (n+1) → ι → ℂ) :
    creation u * (creations p * removals v) + creations p * removals v * creation u =
      ∑ j : Fin (n+1), ((-1 : ℂ) ^ j.val * pairing (v j) u) •
        (creations p * removals (deletion v j)) := by
  rw [Matrix.mul_assoc (creations p), removal_contractions, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc (creations p), creation_sign, Matrix.smul_mul, Matrix.mul_assoc,
    smul_smul, pow_succ, mul_right_comm ((-1 : ℂ) ^ n) (-1), ← mul_pow, neg_mul_neg,
    one_mul, one_pow, one_mul, neg_smul, one_smul, add_neg_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Matrix.mul_smul _ _ _

end QM.Thermal.Fermi
end
