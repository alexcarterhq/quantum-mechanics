module

public import QM.Lindblad.Generator

/-!
# Isolating the identity direction in Choi space

We use output/input indexing. With Ω = ∑ᵢ |i,i⟩ the Choi matrix of the
identity is ΩΩ†, and right multiplication by ΩΩ† is the Choi matrix
of a left multiplication map. All formulas are basis explicit.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Structure

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem choi_apply (T : Super d) (i a j b : d) :
    choi T (i,a) (j,b) = T (Matrix.single a b (1 : ℂ)) i j := rfl

theorem choi_injective : Function.Injective (choi (d := d)) := by
  intro T S h
  exact ContinuousLinearMap.ext fun X => DFunLike.congr_fun
    (show T.toLinearMap = S.toLinearMap from MatrixMap.choi_matrix_inj h) X

def omega (d : Type*) [Fintype d] [DecidableEq d] : Mat (d × d) := choi (1 : Super d)

theorem omega_apply (i a j b : d) :
    omega d (i,a) (j,b) = if i = a ∧ j = b then 1 else 0 := by
  rw [omega, choi_apply, one_apply_eq_self]
  simp [Matrix.single, eq_comm]

theorem omega_adjoint : (omega d)ᴴ = omega d :=
  ((cp_iff 1).mp cp_one).isHermitian.eq

def contract (C : Mat (d × d)) : Mat d := Matrix.of fun i a => ∑ k, C (i,a) (k,k)

theorem choi_left (X : Mat d) (i a j b : d) :
    choi (left X) (i,a) (j,b) = if j = b then X i a else 0 := by
  change (X * Matrix.single a b (1 : ℂ)) i j = _
  by_cases hj : j = b <;> simp [hj]

theorem choi_right_adjoint (X : Mat d) :
    choi (right Xᴴ) = (choi (left X))ᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.conjTranspose_apply, choi_left]
  change (Matrix.single a b (1 : ℂ) * Xᴴ) i j = _
  by_cases hi : i = a <;> simp [hi]

theorem mul_omega (C : Mat (d × d)) : C * omega d = choi (left (contract C)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [choi_left, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j = b <;> simp [hj, omega_apply, contract]

theorem omega_sq : omega d * omega d = (Fintype.card d : ℂ) • omega d := by
  rw [mul_omega]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [choi_left, Matrix.smul_apply, omega_apply]
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [contract, omega_apply, hi, hj]

/-- Projection onto the identity direction when the system is nonempty. -/
def line (d : Type*) [Fintype d] [DecidableEq d] : Mat (d × d) :=
  (Fintype.card d : ℂ)⁻¹ • omega d

def complement (d : Type*) [Fintype d] [DecidableEq d] : Mat (d × d) := 1 - line d

theorem line_adjoint : (line d)ᴴ = line d := by
  simp [line, Matrix.conjTranspose_smul, omega_adjoint]

theorem complement_adjoint : (complement d)ᴴ = complement d := by
  rw [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, line_adjoint]

theorem line_mul_omega [Nonempty d] : line d * omega d = omega d := by
  have hn : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [line, smul_mul_assoc, omega_sq, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem complement_mul_omega [Nonempty d] : complement d * omega d = 0 := by
  rw [complement, sub_mul, one_mul, line_mul_omega, sub_self]

theorem complement_sq [Nonempty d] : complement d * complement d = complement d := by
  conv => lhs; rhs; rw [complement, line]
  rw [mul_sub, mul_one, mul_smul_comm, complement_mul_omega, smul_zero, sub_zero]

end Structure

end QM.Lindblad
end
