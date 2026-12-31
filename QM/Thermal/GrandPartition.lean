module

public import QM.Thermal.Correlation
public import QM.Thermal.Fluctuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The grand partition function

The logarithmic derivative in β is fixed by the expectation of H − μN.
The integration constant is fixed by the Fock-space dimension at β = 0.
This proves factorization over one-body energies without choosing a site
basis that diagonalizes the gas Hamiltonian.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal.Fermi

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def grandPartition (A : HermitianMat ι ℂ) (μ β : ℝ) : ℝ :=
  partition (liftHamiltonian (shifted A μ)) β

theorem grandPartition_pos (A : HermitianMat ι ℂ) (μ β : ℝ) : 0 < grandPartition A μ β :=
  partition_pos _ _

theorem grandPartition_zero (A : HermitianMat ι ℂ) (μ : ℝ) :
    grandPartition A μ 0 = (2 : ℝ) ^ Fintype.card ι := by
  rw [grandPartition, partition_zero, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]

theorem grand_internal (A : HermitianMat ι ℂ) (μ β : ℝ) :
    internalEnergy (liftHamiltonian (shifted A μ)) β =
      ∑ i, (level A i - μ) * fermiDirac β (level A i - μ) := by
  let ρ := gibbs (liftHamiltonian (shifted A μ)) β
  have he := congrArg ρ.exp_val (lift_shifted A μ)
  rw [MState.exp_val_sub, MState.exp_val_smul] at he
  change internalEnergy (liftHamiltonian (shifted A μ)) β =
    (gibbs (liftHamiltonian (shifted A μ)) β).exp_val (liftHamiltonian A) -
    μ * (gibbs (liftHamiltonian (shifted A μ)) β).exp_val (liftHamiltonian 1) at he
  rw [he, grand_mean_energy, grand_mean_number, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_mul]

theorem log_mode_deriv (β E : ℝ) :
    HasDerivAt (fun b => Real.log (1 + Real.exp (-b * E))) (-(E * fermiDirac β E)) β := by
  have h := add_pos zero_lt_one (Real.exp_pos (-β * E))
  have hd := (((hasDerivAt_id' β).neg.mul_const E).exp.const_add 1).log h.ne'
  refine hd.congr_deriv ?_
  simp only [Pi.neg_apply, fermiDirac_fraction]
  ring

theorem grand_log_sum_deriv (A : HermitianMat ι ℂ) (μ β : ℝ) :
    HasDerivAt (fun b => ∑ i, Real.log (1 + Real.exp (-b * (level A i - μ))))
      (-internalEnergy (liftHamiltonian (shifted A μ)) β) β := by
  rw [grand_internal, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (A := fun i b => Real.log (1 + Real.exp (-b * (level A i - μ))))
    fun i _ => log_mode_deriv β _

theorem grand_log_sum (A : HermitianMat ι ℂ) (μ β : ℝ) :
    Real.log (grandPartition A μ β) =
      ∑ i, Real.log (1 + Real.exp (-β * (level A i - μ))) := by
  let f : ℝ → ℝ := fun b => Real.log (grandPartition A μ b) -
    ∑ i, Real.log (1 + Real.exp (-b * (level A i - μ)))
  have hd (b : ℝ) : HasDerivAt f 0 b := by
    have h := (log_partition_deriv (liftHamiltonian (shifted A μ)) b).sub
      (grand_log_sum_deriv A μ b)
    rw [sub_self] at h
    exact h
  have hz : f 0 = 0 := by
    simp [f, grandPartition_zero, Real.log_pow, one_add_one_eq_two]
  exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero
    (fun b => (hd b).differentiableAt) (fun b => (hd b).deriv) β 0).trans hz)

theorem grand_partition_product (A : HermitianMat ι ℂ) (μ β : ℝ) :
    grandPartition A μ β = ∏ i, (1 + Real.exp (-β * (level A i - μ))) := by
  rw [← Real.exp_log (grandPartition_pos A μ β), grand_log_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun _ _ => Real.exp_log (add_pos zero_lt_one (Real.exp_pos _))

theorem grand_log_deriv_mu (A : HermitianMat ι ℂ) (μ β : ℝ) :
    HasDerivAt (fun m => Real.log (grandPartition A m β))
      (β * (gibbs (liftHamiltonian (shifted A μ)) β).exp_val (liftHamiltonian 1)) μ := by
  simp only [grand_log_sum, grand_mean_number, Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun i m => Real.log (1 + Real.exp (-β * (level A i - m))))
  intro i _
  have h := add_pos zero_lt_one (Real.exp_pos (-β * (level A i - μ)))
  have hd := ((((hasDerivAt_id' μ).const_sub (level A i)).const_mul (-β)).exp.const_add 1).log h.ne'
  refine hd.congr_deriv ?_
  rw [fermiDirac_fraction]
  ring

theorem fermiDirac_deriv_mu (E μ β : ℝ) :
    HasDerivAt (fun m => fermiDirac β (E - m))
      (β * (fermiDirac β (E - μ) * (1 - fermiDirac β (E - μ)))) μ := by
  have h := add_pos zero_lt_one (Real.exp_pos (β * (E - μ)))
  have hd := ((((hasDerivAt_id' μ).const_sub E).const_mul β).exp.const_add 1).inv h.ne'
  simp only [fermiDirac, one_div]
  refine hd.congr_deriv ?_
  field_simp
  ring

theorem number_deriv_mu (A : HermitianMat ι ℂ) (μ β : ℝ) :
    HasDerivAt (fun m => (gibbs (liftHamiltonian (shifted A m)) β).exp_val (liftHamiltonian 1))
      (β * ∑ i, fermiDirac β (level A i - μ) * (1 - fermiDirac β (level A i - μ))) μ := by
  simp only [grand_mean_number, Finset.mul_sum]
  exact HasDerivAt.fun_sum (A := fun i m => fermiDirac β (level A i - m))
    fun _ _ => fermiDirac_deriv_mu _ _ _

end QM.Thermal.Fermi
end
