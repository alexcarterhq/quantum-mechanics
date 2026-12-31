module

public import QM.Thermal.Variational
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fluctuations of energy

The derivative of the log partition function is minus the mean energy.
Differentiating once more gives the variance, computed using the actual
second moment of H in the Gibbs density matrix.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

def variance (H : HermitianMat d ℂ) (β : ℝ) : ℝ :=
  (gibbs H β).exp_val (H ^ (2 : ℕ)) - internalEnergy H β ^ 2

theorem second_moment (H : HermitianMat d ℂ) (β : ℝ) :
    (gibbs H β).exp_val (H ^ (2 : ℕ)) = ∑ i, boltzmann H β i * level H i ^ 2 := by
  rw [← HermitianMat.cfc_pow, gibbs_expectation]

theorem variance_sum (H : HermitianMat d ℂ) (β : ℝ) :
    variance H β = ∑ i, boltzmann H β i * (level H i - internalEnergy H β) ^ 2 := by
  let U := internalEnergy H β
  have he : U ^ 2 = 2 * U * (∑ i, boltzmann H β i * level H i) -
      U ^ 2 * ∑ i, boltzmann H β i := by
    rw [← energy_sum, boltzmann_sum]
    change U ^ 2 = 2 * U * U - U ^ 2 * 1
    ring
  rw [variance, second_moment, he]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [U]
  ring

theorem variance_nonneg (H : HermitianMat d ℂ) (β : ℝ) : 0 ≤ variance H β := by
  rw [variance_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (boltzmann_pos H β i).le (sq_nonneg _)

theorem variance_zero_iff (H : HermitianMat d ℂ) (β : ℝ) :
    variance H β = 0 ↔ ∀ i, level H i = internalEnergy H β := by
  rw [variance_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (boltzmann_pos H β i).le (sq_nonneg _))]
  constructor
  · intro h i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (boltzmann_pos H β i).ne'))
  · intro h i _
    rw [h, sub_self, zero_pow (by decide), mul_zero]

theorem scalar_of_variance_zero (H : HermitianMat d ℂ) {β : ℝ} (hv : variance H β = 0) :
    H = internalEnergy H β • (1 : HermitianMat d ℂ) := by
  have h := (variance_zero_iff H β).mp hv
  calc
    H = ∑ i, level H i • eigenProjector H i := energy_expansion H
    _ = internalEnergy H β • (1 : HermitianMat d ℂ) := by
      simp only [h, ← Finset.smul_sum, eigenProjector_sum]

theorem variance_pos (H : HermitianMat d ℂ) (hH : ∀ E : ℝ, H ≠ E • (1 : HermitianMat d ℂ))
    (β : ℝ) : 0 < variance H β :=
  (variance_nonneg H β).lt_of_ne' (fun he => hH _ (scalar_of_variance_zero H he))

theorem partition_deriv (H : HermitianMat d ℂ) (β : ℝ) :
    HasDerivAt (partition H) (-internalEnergy H β * partition H β) β := by
  have he : -internalEnergy H β * partition H β =
      ∑ i, Real.exp (-β * level H i) * (-1 * level H i) := by
    rw [energy_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hz := (partition_pos H β).ne'
    unfold boltzmann
    field_simp
  rw [he, funext (partition_sum H)]
  apply HasDerivAt.fun_sum (A := fun i t => Real.exp (-t * level H i))
  intro i _
  exact ((hasDerivAt_id' β).neg.mul_const (level H i)).exp

theorem log_partition_deriv (H : HermitianMat d ℂ) (β : ℝ) :
    HasDerivAt (fun b => Real.log (partition H b)) (-internalEnergy H β) β := by
  have h := (partition_deriv H β).log (partition_pos H β).ne'
  rwa [mul_div_cancel_right₀ _ (partition_pos H β).ne'] at h

theorem boltzmann_deriv (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    HasDerivAt (fun b => boltzmann H b i)
      (boltzmann H β i * (internalEnergy H β - level H i)) β := by
  have hz := (partition_pos H β).ne'
  have he := ((hasDerivAt_id' β).neg.mul_const (level H i)).exp
  refine (he.div (partition_deriv H β) hz).congr_deriv ?_
  unfold boltzmann
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem internalEnergy_deriv (H : HermitianMat d ℂ) (β : ℝ) :
    HasDerivAt (internalEnergy H) (-variance H β) β := by
  have he : -variance H β = ∑ i, boltzmann H β i *
      (internalEnergy H β - level H i) * level H i := by
    rw [variance, second_moment, neg_sub, pow_two, energy_sum H β]
    let U := ∑ i, boltzmann H β i * level H i
    change U * U - _ = _
    conv_lhs => lhs; rhs; unfold U
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [U]
    ring
  rw [funext (energy_sum H), he]
  apply HasDerivAt.fun_sum (A := fun i t => boltzmann H t i * level H i)
  intro i _
  exact (boltzmann_deriv H β i).mul_const _

theorem log_partition_second (H : HermitianMat d ℂ) (β : ℝ) :
    HasDerivAt (deriv (fun b => Real.log (partition H b))) (variance H β) β := by
  have he : deriv (fun b => Real.log (partition H b)) = fun b => -internalEnergy H b :=
    funext fun b => (log_partition_deriv H b).deriv
  rw [he, ← neg_neg (variance H β)]
  exact (internalEnergy_deriv H β).neg

theorem entropy_deriv (H : HermitianMat d ℂ) (β : ℝ) :
    HasDerivAt (fun b => Sᵥₙ (gibbs H b)) (-β * variance H β) β := by
  simp only [entropy_gibbs]
  refine ((log_partition_deriv H β).add
    ((hasDerivAt_id' β).mul (internalEnergy_deriv H β))).congr_deriv ?_
  ring

theorem internalEnergy_antitone (H : HermitianMat d ℂ) : Antitone (internalEnergy H) := by
  apply antitone_of_deriv_nonpos (fun β => (internalEnergy_deriv H β).differentiableAt)
  intro β
  rw [(internalEnergy_deriv H β).deriv]
  exact neg_nonpos.mpr (variance_nonneg H β)

theorem internalEnergy_strictAnti (H : HermitianMat d ℂ)
    (hH : ∀ E : ℝ, H ≠ E • (1 : HermitianMat d ℂ)) : StrictAnti (internalEnergy H) := by
  apply strictAnti_of_deriv_neg
  intro β
  rw [(internalEnergy_deriv H β).deriv]
  exact neg_neg_of_pos (variance_pos H hH β)

end QM.Thermal
end
