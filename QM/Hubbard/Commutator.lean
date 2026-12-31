module

public import QM.Hubbard.Model
import Mathlib.Tactic.Abel

/-! # Algebra of commutators for finite Fock operators -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {M : Type*} [Fintype M]

theorem adjoint_zero : star (0 : Op M) = 0 := by
  rw [ContinuousLinearMap.star_eq_adjoint, map_zero]

theorem scale_zero (z : ℂ) : z • (0 : Op M) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply]
  exact smul_zero _

theorem zero_scale (P : Op M) : (0 : ℂ) • P = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply]
  exact zero_smul _ _

def bracket (A B : Op M) : Op M := A * B - B * A

theorem bracket_eq_zero {A B : Op M} : bracket A B = 0 ↔ Commute A B :=
  sub_eq_zero

theorem bracket_swap (A B : Op M) : bracket A B = -bracket B A := by
  rw [bracket, bracket, neg_sub]

theorem bracket_star (A B : Op M) : star (bracket A B) = bracket (star B) (star A) := by
  rw [bracket, adjoint_sub, star_mul, star_mul, bracket]

theorem bracket_add_left (A B C : Op M) :
    bracket (A+B) C = bracket A C + bracket B C := by
  rw [bracket, add_mul, mul_add, bracket, bracket]
  abel

theorem bracket_add_right (A B C : Op M) :
    bracket A (B+C) = bracket A B + bracket A C := by
  rw [bracket, add_mul, mul_add, bracket, bracket]
  abel

theorem bracket_sub_left (A B C : Op M) :
    bracket (A-B) C = bracket A C - bracket B C := by
  rw [bracket, sub_mul, mul_sub, bracket, bracket]
  abel

theorem bracket_sub_right (A B C : Op M) :
    bracket A (B-C) = bracket A B - bracket A C := by
  rw [bracket, sub_mul, mul_sub, bracket, bracket]
  abel

theorem bracket_mul_left (A B C : Op M) :
    bracket (A*B) C = A * bracket B C + bracket A C * B := by
  rw [bracket, bracket, bracket, mul_sub, sub_mul]
  simp only [mul_assoc]
  abel

theorem bracket_mul_right (A B C : Op M) :
    bracket A (B*C) = bracket A B * C + B * bracket A C := by
  rw [bracket, bracket, bracket, mul_sub, sub_mul]
  simp only [mul_assoc]
  abel

theorem bracket_scale_left (A B : Op M) (z : ℂ) : bracket (z • A) B = z • bracket A B := by
  rw [bracket, scale_mul, mul_scale, bracket]
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, smul_apply, smul_sub]

theorem bracket_scale_right (A B : Op M) (z : ℂ) : bracket A (z • B) = z • bracket A B := by
  rw [bracket, scale_mul, mul_scale, bracket]
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, smul_apply, smul_sub]

theorem bracket_sum_left {K : Type*} (s : Finset K) (F : K → Op M) (A : Op M) :
    bracket (∑ k ∈ s, F k) A = ∑ k ∈ s, bracket (F k) A := by
  simp only [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem bracket_sum_right {K : Type*} (s : Finset K) (F : K → Op M) (A : Op M) :
    bracket A (∑ k ∈ s, F k) = ∑ k ∈ s, bracket A (F k) := by
  simp only [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem bracket_apply (A B : Op M) (x : Space M) :
    A (B x) = B (A x) + bracket A B x := by
  change _ = _ + (A (B x) - B (A x))
  abel

theorem bracket_adjoint {H A : Op M} {r : ℝ} (hH : IsSelfAdjoint H)
    (h : bracket H A = (r : ℂ) • A) :
    bracket H (star A) = ((-r : ℝ) : ℂ) • star A := by
  rw [bracket_swap, ← hH.star_eq, ← bracket_star, h, star_smul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_neg]
  apply ContinuousLinearMap.ext
  intro x
  simp only [neg_apply, smul_apply, neg_smul]

variable [LinearOrder M]

theorem transfer_create (i j k : M) :
    bracket (transfer i j) (create k) = if j = k then create i else 0 := by
  rw [bracket, transfer, mul_assoc, eq_sub_of_add_eq (car_mixed j k), mul_sub,
    ← mul_assoc, ← mul_assoc (create k), eq_neg_of_add_eq_zero_left (car_create k i),
    neg_mul_op, sub_neg_eq_add, sub_add_cancel]
  by_cases h : j = k <;> simp [h]

theorem transfer_annihilate (i j k : M) :
    bracket (transfer i j) (annihilate k) = if i = k then -annihilate j else 0 := by
  rw [bracket_swap, ← star_create k, ← transfer_adjoint j i,
    ← bracket_star, transfer_create]
  by_cases h : i = k <;> simp [h, star_create, adjoint_zero]

theorem bracket_number_create (i : M) : bracket (number M) (create i) = create i :=
  number_create i

end QM.Hubbard
end
