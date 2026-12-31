module

public import QM.AngularMomentum.Half
public import QM.AngularMomentum.Pair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projective angular-momentum measurements

The imported modules construct the spin representations, connect them to
the Pauli and Bell examples, and diagonalize sums of angular momenta.
Here a three-level example tests the first two moments of the Jz distribution.
-/

@[expose] public section
noncomputable section
namespace QM.AngularMomentum

variable {n : ℕ}

/-- Expectation of Jz on a normalized state, in units of ℏ. -/
def meanZ (ψ : Space n) : ℝ := ∑ a, magnetic a * weight a ψ

/-- Variance of Jz on a normalized state, in units of ℏ². -/
def varianceZ (ψ : Space n) : ℝ := ∑ a, (magnetic a - meanZ ψ) ^ 2 * weight a ψ

theorem varianceZ_nonneg (ψ : Space n) : 0 ≤ varianceZ ψ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (weight_nonneg i ψ)

theorem meanZ_expectation (ψ : Space n) : meanZ ψ = (inner ℂ ψ (spinZ n ψ)).re := by
  rw [meanZ, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_eq, Complex.sq_norm, RCLike.inner_apply, spinZ_apply]
  simp [Complex.normSq_apply]
  ring

namespace One

/-- In the ordered basis m=1,0,−1, the middle amplitude is purely imaginary. -/
def state : Space 2 := !₂[(1 / 2 : ℂ), Complex.I * (Bell.r : ℂ), (1 / 2 : ℂ)]

theorem weights : weight 0 state = 1 / 4 ∧ weight 1 state = 1 / 2 ∧ weight 2 state = 1 / 4 := by
  norm_num [weight_eq, state, PiLp.toLp_apply, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Bell.r_sq]

theorem normalized_state : ‖state‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    ← weight_eq, ← weight_eq, ← weight_eq, weights.1, weights.2.1, weights.2.2]
  norm_num

theorem mean : meanZ state = 0 := by
  rw [meanZ, Fin.sum_univ_three, weights.1, weights.2.1, weights.2.2]
  norm_num [magnetic, spin]

theorem variance : varianceZ state = 1 / 2 := by
  rw [varianceZ, mean, Fin.sum_univ_three, weights.1, weights.2.1, weights.2.2]
  norm_num [magnetic, spin]

theorem deviation : Real.sqrt (varianceZ state) = Real.sqrt 2 / 2 := by
  rw [variance]
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num)
    (div_nonneg (Real.sqrt_nonneg _) zero_le_two)).mpr Bell.r_sq.symm

theorem total_squared :
    (PhyslibAlpha.Sl2.AngularMomentumRepresentation.standard 2).Jsq (toStandard 2 state) =
      (2 : ℂ) • toStandard 2 state := by
  rw [toStandard_Jsq, map_smul]
  norm_num [casimir, spin]

end One
end QM.AngularMomentum
end
