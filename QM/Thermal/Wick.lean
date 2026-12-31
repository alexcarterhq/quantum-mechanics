module

public import QM.Thermal.Strings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite-temperature fermionic Wick theorem

In the grand canonical state of an arbitrary number-conserving quadratic
Hamiltonian, the expectation of any balanced normal-ordered string
is a determinant of two-point correlations. This proof uses the thermal
energy-shift identity and the CAR, followed by Laplace expansion.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal.Fermi

open Fermion
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ}

def average (A : HermitianMat ι ℂ) (β : ℝ) : FockMatrix ι →ₗ[ℂ] ℂ where
  toFun X := ((gibbs (liftHamiltonian A) β).M.mat * X).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl

@[simp] theorem average_one (A : HermitianMat ι ℂ) (β : ℝ) :
    average A β 1 = 1 := by
  change ((gibbs (liftHamiltonian A) β).M.mat * 1).trace = 1
  rw [Matrix.mul_one]
  exact (gibbs (liftHamiltonian A) β).tr'

theorem average_pair (A : HermitianMat ι ℂ) (β : ℝ) (u v : ι → ℂ) :
    average A β (creation u * removal v) = correlation A β u v := by
  rw [correlation, map_mul asMatrix]
  rfl

theorem thermal_exchange (A : HermitianMat ι ℂ) (β : ℝ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) (Y : FockMatrix ι) :
    average A β (creation u * Y) = (fermiDirac β E : ℂ) *
      average A β (creation u * Y + Y * creation u) := by
  have he : average A β (creation u * Y) =
      (Real.exp (-β * E) : ℂ) * average A β (Y * creation u) :=
    trace_balance (raises_creator A hu) β Y
  have hn : (1 : ℂ) + (Real.exp (-β * E) : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos zero_lt_one (Real.exp_pos (-β * E))).ne'
  rw [map_add, he, fermiDirac_fraction, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  field_simp
  ring

theorem contraction_eigenmode (A : HermitianMat ι ℂ) (β : ℝ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) (p : Fin n → ι → ℂ) (v : Fin (n+1) → ι → ℂ) :
    average A β (creation u * (creations p * removals v)) =
      ∑ j : Fin (n+1), (-1 : ℂ) ^ j.val * correlation A β u (v j) *
        average A β (creations p * removals (deletion v j)) := by
  rw [thermal_exchange A β hu, normal_anticommutator, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, correlation_eigenmode A β hu, pairing]
  ring

private def marked (A : HermitianMat ι ℂ) (β : ℝ) (Y : FockMatrix ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] ℂ where
  toFun u := average A β (creation u.ofLp * Y)
  map_add' u v := by
    simp only [WithLp.ofLp_add, creation, creator_add, map_add, Matrix.add_mul]
  map_smul' c u := by
    simp only [WithLp.ofLp_smul, creation, creator_smul, map_smul, Matrix.smul_mul]
    rfl

theorem creator_expansion (A : HermitianMat ι ℂ) (β : ℝ) (u : ι → ℂ) (Y : FockMatrix ι) :
    average A β (creation u * Y) =
      ∑ i, ⟪A.H.eigenvectorBasis i, WithLp.toLp 2 u⟫_ℂ *
        average A β (creation (A.H.eigenvectorBasis i).ofLp * Y) := by
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  change marked A β Y x = _
  rw [← A.H.eigenvectorBasis.sum_repr' x, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem thermal_contraction (A : HermitianMat ι ℂ) (β : ℝ) (u : ι → ℂ)
    (p : Fin n → ι → ℂ) (v : Fin (n+1) → ι → ℂ) :
    average A β (creation u * (creations p * removals v)) =
      ∑ j : Fin (n+1), (-1 : ℂ) ^ j.val * correlation A β u (v j) *
        average A β (creations p * removals (deletion v j)) := by
  rw [creator_expansion]
  have he (i : ι) := contraction_eigenmode A β (A.H.mulVec_eigenvectorBasis i) p v
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← average_pair A β u, creator_expansion A β u, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [average_pair]
  ring

def correlationMatrix (A : HermitianMat ι ℂ) (β : ℝ) (u v : Fin n → ι → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => correlation A β (u i) (v j)

theorem wick (A : HermitianMat ι ℂ) (β : ℝ) (u v : Fin n → ι → ℂ) :
    average A β (creations u * removals v) = (correlationMatrix A β u v).det := by
  induction n with
  | zero => rw [creations_zero, removals_zero, one_mul, average_one, Matrix.det_isEmpty]
  | succ n ih =>
    rw [creations_succ, Matrix.mul_assoc, thermal_contraction, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    rfl

private theorem square_nonneg {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d)
    (X : Matrix d d ℂ) : 0 ≤ (ρ.M.mat * (X * star X)).trace := by
  let B : HermitianMat d ℂ :=
    ⟨X * Xᴴ, (Matrix.posSemidef_self_mul_conjTranspose X).isHermitian⟩
  have hB : 0 ≤ B := HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_self_mul_conjTranspose X)
  change 0 ≤ (ρ.M.mat * B.mat).trace
  rw [← HermitianMat.inner_eq_trace_rc, RCLike.ofReal_eq_complex_ofReal]
  change 0 ≤ (ρ.exp_val B : ℂ)
  exact_mod_cast MState.exp_val_nonneg ρ hB

theorem wick_positive (A : HermitianMat ι ℂ) (β : ℝ) (u : Fin n → ι → ℂ) :
    0 ≤ (correlationMatrix A β u u).det := by
  rw [← wick A β u u, ← creations_adjoint u]
  exact square_nonneg (gibbs (liftHamiltonian A) β) (creations u)

end QM.Thermal.Fermi
end
