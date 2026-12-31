module

public import QM.Thermal.Spectral
import Mathlib.Tactic.Ring

/-!
# Canonical ensemble

H is a finite Hermitian Hamiltonian. The real inverse temperature β is
1/(k_B T), so βE is dimensionless. Definitions make sense at β = 0
and also at negative β. The minimizing theorem uses β > 0.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace
open HermitianMat

variable {d : Type*} [Fintype d] [DecidableEq d]

def weight (H : HermitianMat d ℂ) (β : ℝ) : HermitianMat d ℂ :=
  ((-β) • H).exp

def partition (H : HermitianMat d ℂ) (β : ℝ) : ℝ := (weight H β).trace

def boltzmann (H : HermitianMat d ℂ) (β : ℝ) (i : d) : ℝ :=
  Real.exp (-β * level H i) / partition H β

theorem weight_cfc (H : HermitianMat d ℂ) (β : ℝ) :
    weight H β = H.cfc (fun E => Real.exp (-β * E)) := by
  rw [weight, HermitianMat.exp, ← H.cfc_const_mul_id (-β), ← cfc_comp_apply]

theorem partition_sum (H : HermitianMat d ℂ) (β : ℝ) :
    partition H β = ∑ i, Real.exp (-β * level H i) := by
  rw [partition, weight_cfc, trace_cfc_eq]

@[simp] theorem weight_zero (H : HermitianMat d ℂ) : weight H 0 = 1 := by
  rw [weight_cfc]
  simp

@[simp] theorem partition_zero (H : HermitianMat d ℂ) :
    partition H 0 = (Fintype.card d : ℝ) := by
  rw [partition, weight_zero, trace_one]

theorem log_weight (H : HermitianMat d ℂ) (β : ℝ) : (weight H β).log = (-β) • H := by
  rw [weight, HermitianMat.log, HermitianMat.exp, ← cfc_comp_apply]
  simp

theorem weight_commute (H : HermitianMat d ℂ) (β : ℝ) :
    Commute (weight H β).mat H.mat := by
  apply Commute.exp_left'
  rw [mat_smul]
  exact (Commute.refl H.mat).smul_left (-β)

variable [Nonempty d]

theorem partition_pos (H : HermitianMat d ℂ) (β : ℝ) : 0 < partition H β :=
  trace_pos (exp_pos ((-β) • H))

theorem boltzmann_pos (H : HermitianMat d ℂ) (β : ℝ) (i : d) : 0 < boltzmann H β i :=
  div_pos (Real.exp_pos _) (partition_pos H β)

theorem boltzmann_sum (H : HermitianMat d ℂ) (β : ℝ) : ∑ i, boltzmann H β i = 1 := by
  unfold boltzmann
  rw [← Finset.sum_div, ← partition_sum, div_self (partition_pos H β).ne']

/-- A trace-one positive matrix obtained by spectral functional calculus. -/
def gibbs (H : HermitianMat d ℂ) (β : ℝ) : MState d where
  M := (partition H β)⁻¹ • weight H β
  nonneg := smul_nonneg (inv_nonneg.mpr (partition_pos H β).le) (exp_nonneg _)
  tr := by rw [trace_smul, ← partition, inv_mul_cancel₀ (partition_pos H β).ne']

theorem gibbs_matrix (H : HermitianMat d ℂ) (β : ℝ) :
    (gibbs H β).M = (partition H β)⁻¹ • ((-β) • H).exp := rfl

theorem gibbs_cfc (H : HermitianMat d ℂ) (β : ℝ) :
    (gibbs H β).M = H.cfc (fun E => Real.exp (-β * E) / partition H β) := by
  change (partition H β)⁻¹ • weight H β = _
  rw [weight_cfc, ← HermitianMat.cfc_const_mul]
  simp only [div_eq_inv_mul]

theorem gibbs_expansion (H : HermitianMat d ℂ) (β : ℝ) :
    (gibbs H β).M = ∑ i, boltzmann H β i • eigenProjector H i := by
  rw [gibbs_cfc, cfc_expansion]
  rfl

theorem gibbs_nonsingular (H : HermitianMat d ℂ) (β : ℝ) : (gibbs H β).M.NonSingular := by
  rw [gibbs_cfc]
  exact cfc_nonSingular _ _ fun i => (boltzmann_pos H β i).ne'

theorem gibbs_posDef (H : HermitianMat d ℂ) (β : ℝ) : (gibbs H β).M.mat.PosDef :=
  (nonSingular_iff_posDef_of_PSD (gibbs H β).nonneg).mp (gibbs_nonsingular H β)

theorem gibbs_commute (H : HermitianMat d ℂ) (β : ℝ) :
    Commute (gibbs H β).M.mat H.mat := by
  rw [gibbs_matrix, mat_smul]
  exact (weight_commute H β).smul_left _

theorem log_gibbs (H : HermitianMat d ℂ) (β : ℝ) :
    (gibbs H β).M.log = (-Real.log (partition H β)) • 1 + (-β) • H := by
  rw [gibbs_matrix, log_smul (inv_ne_zero (partition_pos H β).ne'), Real.log_inv]
  exact congrArg (_ + ·) (log_weight H β)

theorem gibbs_probability (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    (gibbs H β).exp_val (eigenProjector H i) = boltzmann H β i := by
  rw [MState.exp_val, gibbs_cfc, cfc_inner_eigenProjector]
  rfl

theorem gibbs_expectation (H : HermitianMat d ℂ) (β : ℝ) (f : ℝ → ℝ) :
    (gibbs H β).exp_val (H.cfc f) = ∑ i, boltzmann H β i * f (level H i) := by
  rw [MState.exp_val, gibbs_cfc, inner_cfc_same, trace_cfc_eq]
  rfl

def internalEnergy (H : HermitianMat d ℂ) (β : ℝ) : ℝ := (gibbs H β).exp_val H

theorem energy_sum (H : HermitianMat d ℂ) (β : ℝ) :
    internalEnergy H β = ∑ i, boltzmann H β i * level H i := by
  simpa only [internalEnergy, cfc_id, id_eq] using gibbs_expectation H β id

theorem gibbs_zero_matrix (H : HermitianMat d ℂ) :
    (gibbs H 0).M = (Fintype.card d : ℝ)⁻¹ • (1 : HermitianMat d ℂ) := by
  change (partition H 0)⁻¹ • weight H 0 = _
  rw [partition_zero, weight_zero]

theorem gibbs_zero (H : HermitianMat d ℂ) : gibbs H 0 = MState.uniform := by
  apply MState.M_Injective
  rw [gibbs_zero_matrix, MState.uniform, MState.coe_ofClassical]
  apply HermitianMat.ext
  ext i j
  by_cases h : i = j <;>
    simp [HermitianMat.diagonal, ProbDistribution.uniform, h, RCLike.real_smul_eq_coe_mul]

end QM.Thermal
end
