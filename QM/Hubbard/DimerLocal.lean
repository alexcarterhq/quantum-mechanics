module

public import QM.Hubbard.DimerGate
public import QM.Hubbard.LocalAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Local spin operators on the separated-spin register -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open scoped Kronecker
local notation "jointOp" => Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ)

def bit (i : Fin 2) : Bool := ![false,true] i

def spinKet (i j : Fin 2) : Vec := wedge (label 0 (bit i)) (label 1 (bit j))

theorem register_sum (v : Bell.Space) :
    register v = ∑ i, ∑ j, v (i,j) • spinKet i j := by
  rw [register_eq, spins, ← w2, ← w3, ← w4, ← w5]
  simp only [Fin.sum_univ_two, add_assoc]
  rfl

theorem left_flip (σ τ α β : Bool) :
    transfer (label 0 σ) (label 0 τ) (wedge (label 0 α) (label 1 β)) =
      if τ = α then wedge (label 0 σ) (label 1 β) else 0 := by
  have he : transfer (label 0 σ) (label 0 τ) (vacuum Orb) = 0 := by
    simp [transfer, mul_apply_eq_comp]
  rw [wedge_action he]
  by_cases h : τ = α <;> simp [transfer_create, h, wedge]

theorem right_flip (σ τ α β : Bool) :
    transfer (label 1 σ) (label 1 τ) (wedge (label 0 α) (label 1 β)) =
      if τ = β then wedge (label 0 α) (label 1 σ) else 0 := by
  have he : transfer (label 1 σ) (label 1 τ) (vacuum Orb) = 0 := by
    simp [transfer, mul_apply_eq_comp]
  rw [wedge_action he]
  by_cases h : τ = β <;> simp [transfer_create, h, wedge]

theorem left_unit (i j k l : Fin 2) :
    localUnit (0 : Site) i j (spinKet k l) = if j = k then spinKet i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [localUnit, mul_apply_eq_comp, spinKet, bit, up, down, left_flip]

theorem right_unit (i j k l : Fin 2) :
    localUnit (1 : Site) i j (spinKet k l) = if j = l then spinKet k i else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [localUnit, mul_apply_eq_comp, spinKet, bit, up, down, right_flip]

theorem left_spin (A : Bell.Local) (k l : Fin 2) :
    localSpin (0 : Site) A (spinKet k l) = ∑ i, A i k • spinKet i l := by
  rw [localSpin, lift_eq, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.sum_apply, Finset.sum_eq_single k]
  · simp [smul_apply, left_unit]
  · intro j _ hj
    simp [smul_apply, left_unit, hj]
  simp

theorem right_spin (A : Bell.Local) (k l : Fin 2) :
    localSpin (1 : Site) A (spinKet k l) = ∑ i, A i l • spinKet k i := by
  rw [localSpin, lift_eq, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.sum_apply, Finset.sum_eq_single l]
  · simp [smul_apply, right_unit]
  · intro j _ hj
    simp [smul_apply, right_unit, hj]
  simp

theorem matrix_entry (A : Bell.Joint) (v : Bell.Space) (i j : Fin 2) :
    jointOp A v (i,j) = ∑ k, ∑ l, A (i,j) (k,l) * v (k,l) := by
  change A.mulVec v.ofLp (i,j) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem left_register (A : Bell.Local) (v : Bell.Space) :
    localSpin (0 : Site) A (register v) =
      register (jointOp (A ⊗ₖ (1 : Bell.Local)) v) := by
  simp [register_sum, left_spin, matrix_entry, Matrix.one_apply]
  module

theorem right_register (A : Bell.Local) (v : Bell.Space) :
    localSpin (1 : Site) A (register v) =
      register (jointOp ((1 : Bell.Local) ⊗ₖ A) v) := by
  simp [register_sum, right_spin, matrix_entry, Matrix.one_apply]
  module

theorem joint_register (A B : Bell.Local) (v : Bell.Space) :
    (localSpin (0 : Site) A * localSpin (1 : Site) B) (register v) =
      register (jointOp (A ⊗ₖ B) v) := by
  rw [mul_apply_eq_comp, right_register, left_register, ← mul_apply_eq_comp,
    ← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

theorem left_onsite (A : Bell.Local) (v : Bell.Space) :
    onsite (0 : Site) A (register v) =
      register (jointOp (A ⊗ₖ (1 : Bell.Local)) v) := by
  rw [onsite, add_apply, sub_apply, left_register, left_register,
    Matrix.one_kronecker_one, map_one]
  simp

theorem right_onsite (A : Bell.Local) (v : Bell.Space) :
    onsite (1 : Site) A (register v) =
      register (jointOp ((1 : Bell.Local) ⊗ₖ A) v) := by
  rw [onsite, add_apply, sub_apply, right_register, right_register,
    Matrix.one_kronecker_one, map_one]
  simp

theorem joint_onsite (A B : Bell.Local) (v : Bell.Space) :
    (onsite (0 : Site) A * onsite (1 : Site) B) (register v) =
      register (jointOp (A ⊗ₖ B) v) := by
  rw [mul_apply_eq_comp, right_onsite, left_onsite, ← mul_apply_eq_comp,
    ← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

end Dimer

end QM.Hubbard
end
