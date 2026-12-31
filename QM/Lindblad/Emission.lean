module

public import QM.Lindblad.Damping
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Photon counting and measurement of the damped qubit

The two Kraus operators correspond to no emission and to a jump.
We compute both the jump probability and the remaining excited population.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem basis_mat (i : d) : (MState.pure (Ket.basis i)).m = Matrix.single i i 1 := by
  ext j k
  simp [MState.pure_apply, Ket.basis, Ket.apply, Matrix.single, ite_and, eq_comm]
  split_ifs <;> rfl

def readout (d : Type*) [Fintype d] [DecidableEq d] : POVM d d where
  mats i := (MState.pure (Ket.basis i)).M
  nonneg i := (MState.pure (Ket.basis i)).nonneg
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change ∑ i : d, (MState.pure (Ket.basis i)).m = 1
    simp_rw [basis_mat]
    exact Matrix.sum_single_one

theorem readout_eq (ρ : MState d) (i : d) :
    ((readout d).measure ρ i : ℝ) = (ρ.m i i).re := by
  rw [Composite.born]
  change (ρ.m * (MState.pure (Ket.basis i)).m).trace.re = _
  rw [basis_mat, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

open scoped NNReal

namespace Damping

variable (h : Hbar) (γ t : ℝ≥0)

def probability : ℝ := 1 - Real.exp (-(γ : ℝ) * t)

theorem probability_mem : probability γ t ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr γ.val_nonneg) t.val_nonneg)),
    sub_le_self _ (Real.exp_pos _).le⟩

def quiet : Q := !![1,0;0,(Real.exp (-((γ : ℝ)/2)*t) : ℂ)]

def click : Q := !![0,(Real.sqrt (probability γ t) : ℂ); 0,0]

theorem click_sq :
    (Real.sqrt (probability γ t) : ℂ)^2 = 1 - (Real.exp (-(γ : ℝ) * t) : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (probability_mem γ t).1,
    probability, Complex.ofReal_sub, Complex.ofReal_one]

theorem quiet_sq :
    (Real.exp (-((γ : ℝ)/2)*t) : ℂ)^2 = (Real.exp (-(γ : ℝ)*t) : ℂ) := by
  rw [pow_two, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

theorem complete : (quiet γ t)ᴴ * quiet γ t + (click γ t)ᴴ * click γ t = 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [quiet, click, -Complex.ofReal_exp, -neg_mul]
  rw [← pow_two, ← pow_two, quiet_sq, click_sq]
  ring

theorem emitted (X : Q) :
    click γ t * X * (click γ t)ᴴ =
      ((probability γ t : ℂ) * X 1 1) • ground.m := by
  rw [ground_mat]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [click]
  rw [mul_right_comm, ← pow_two, ← Complex.ofReal_pow,
    Real.sq_sqrt (probability_mem γ t).1]

theorem kraus (X : Q) :
    ((model h γ).channel t).map X =
      quiet γ t * X * (quiet γ t)ᴴ + click γ t * X * (click γ t)ᴴ := by
  rw [Model.channel_apply, flow_eq, emitted, ground_mat]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [matrix, quiet, probability, -Complex.ofReal_exp, -neg_mul]
  · ring
  · rw [mul_right_comm, ← pow_two, quiet_sq]

theorem survival (ρ : MState (Fin 2)) :
    ((readout (Fin 2)).measure ((model h γ).channel t ρ) 1 : ℝ) =
      Real.exp (-(γ : ℝ) * t) * ((readout (Fin 2)).measure ρ 1 : ℝ) := by
  rw [readout_eq, readout_eq, population, Complex.re_ofReal_mul]

theorem emission (ρ : MState (Fin 2)) :
    (click γ t * ρ.m * (click γ t)ᴴ).trace.re =
      probability γ t * ((readout (Fin 2)).measure ρ 1 : ℝ) := by
  rw [emitted, Matrix.trace_smul, ground.tr', smul_eq_mul, mul_one, readout_eq,
    Complex.re_ofReal_mul]

theorem population_balance (ρ : MState (Fin 2)) :
    ((readout (Fin 2)).measure ((model h γ).channel t ρ) 1 : ℝ) +
      (click γ t * ρ.m * (click γ t)ᴴ).trace.re =
        ((readout (Fin 2)).measure ρ 1 : ℝ) := by
  rw [survival, emission, probability]
  ring

end Damping

end QM.Lindblad
end
