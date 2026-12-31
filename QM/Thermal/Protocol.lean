module

public import QM.Thermal.Unitary
public import QuantumInfo.Measurements.POVM
import Mathlib.Tactic.Ring

/-!
# Two projective energy measurements

An energy measurement resolves a chosen orthonormal eigenbasis, including
the degeneracy labels. The first measurement on a canonical state prepares
the corresponding eigenprojector. A unitary drive is followed by the
second measurement. We prove both marginals of the joint law.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

def energyMeasurement (H : HermitianMat d ℂ) : POVM d d where
  mats := eigenProjector H
  nonneg := eigenProjector_nonneg H
  normalized := eigenProjector_sum H

def energyState (H : HermitianMat d ℂ) (i : d) : MState d where
  M := eigenProjector H i
  nonneg := eigenProjector_nonneg H i
  tr := eigenProjector_trace H i

theorem energy_outcome (H : HermitianMat d ℂ) (ρ : MState d) (i : d) :
    ((energyMeasurement H).measure ρ i : ℝ) = ρ.exp_val (eigenProjector H i) := by
  change ⟪eigenProjector H i, ρ.M⟫ = ⟪ρ.M, eigenProjector H i⟫
  rw [real_inner_comm]

theorem energy_repeat (H : HermitianMat d ℂ) (i j : d) :
    ((energyMeasurement H).measure (energyState H i) j : ℝ) = if i = j then 1 else 0 := by
  rw [energy_outcome]
  exact eigenProjector_inner H i j

theorem energy_mean (H : HermitianMat d ℂ) (ρ : MState d) :
    ρ.exp_val H = ∑ i, ρ.exp_val (eigenProjector H i) * level H i := by
  have he := congrArg ρ.exp_val (energy_expansion H)
  rw [he]
  simp only [MState.exp_val, inner_sum, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def transition (H K : HermitianMat d ℂ) (U : Drive d) (i j : d) : ℝ :=
  (drive U (energyState H i)).exp_val (eigenProjector K j)

theorem transition_reverse (H K : HermitianMat d ℂ) (U : Drive d) (i j : d) :
    transition H K U i j = transition K H (star U) j i := by
  rw [transition, drive_expectation, transition, MState.exp_val, MState.exp_val,
    drive_matrix, real_inner_comm]
  rfl

theorem transition_nonneg (H K : HermitianMat d ℂ) (U : Drive d) (i j : d) :
    0 ≤ transition H K U i j :=
  MState.exp_val_nonneg _ (eigenProjector_nonneg _ _)

theorem transition_row (H K : HermitianMat d ℂ) (U : Drive d) (i : d) :
    ∑ j, transition H K U i j = 1 := by
  simp only [transition, MState.exp_val, ← inner_sum, eigenProjector_sum,
    HermitianMat.inner_one, MState.tr]

theorem transition_column (H K : HermitianMat d ℂ) (U : Drive d) (j : d) :
    ∑ i, transition H K U i j = 1 := by
  simp_rw [transition_reverse H K U]
  exact transition_row _ _ _ _

variable [Nonempty d]

theorem gibbs_measure (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    ((energyMeasurement H).measure (gibbs H β) i : ℝ) = boltzmann H β i := by
  rw [energy_outcome, gibbs_probability]

theorem gibbs_project (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    (eigenProjector H i).mat * (gibbs H β).M.mat =
      boltzmann H β i • (eigenProjector H i).mat := by
  rw [gibbs_expansion, HermitianMat.mat_finset_sum, Finset.mul_sum]
  simp only [HermitianMat.mat_smul, Matrix.mul_smul, eigenProjector_mul]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hji
    rw [ite_eq_right hji.symm, smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The unnormalized Lüders branch is the Born probability times the
prepared density matrix. Each first outcome has strictly positive weight. -/
theorem gibbs_branch (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    (eigenProjector H i).mat * (gibbs H β).M.mat * (eigenProjector H i).mat =
      boltzmann H β i • (energyState H i).M.mat := by
  rw [gibbs_project, Matrix.smul_mul, eigenProjector_mul, ite_eq_left rfl]
  rfl

def joint (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) (i j : d) : ℝ :=
  boltzmann H β i * transition H K U i j

theorem joint_measure (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) (i j : d) :
    joint H K U β i j =
      ((energyMeasurement H).measure (gibbs H β) i : ℝ) *
      ((energyMeasurement K).measure (drive U (energyState H i)) j : ℝ) := by
  rw [gibbs_measure, energy_outcome]
  rfl

theorem joint_nonneg (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) (i j : d) :
    0 ≤ joint H K U β i j :=
  mul_nonneg (boltzmann_pos H β i).le (transition_nonneg _ _ _ _ _)

omit [Nonempty d] in
theorem joint_first (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) (i : d) :
    ∑ j, joint H K U β i j = boltzmann H β i := by
  simp only [joint, ← Finset.mul_sum, transition_row, mul_one]

theorem joint_second (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) (j : d) :
    ∑ i, joint H K U β i j = (drive U (gibbs H β)).exp_val (eigenProjector K j) := by
  simp only [joint, transition, drive_expectation]
  simp only [MState.exp_val, gibbs_expansion, sum_inner, real_inner_smul_left]
  rfl

theorem joint_normalized (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) :
    ∑ i, ∑ j, joint H K U β i j = 1 := by
  simp only [joint_first, boltzmann_sum]

def work (H K : HermitianMat d ℂ) (i j : d) : ℝ := level K j - level H i

theorem meanWork_measure (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) :
    meanWork H K U β = ∑ i, ∑ j, joint H K U β i j * work H K i j := by
  rw [meanWork, energy_mean K, energy_sum]
  simp_rw [work, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm (f := fun i j => joint H K U β i j * level K j)]
    simp only [← Finset.sum_mul, joint_second]
  · simp only [← Finset.sum_mul, joint_first]

end QM.Thermal
end
