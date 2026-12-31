module

public import QM.Planck.Distribution
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mean occupation and energy of the quantum harmonic oscillator

The thermal part of the mean energy is the level spacing times the
mean occupation. The actual spectral expectation includes the energy
of the ground state.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave

variable (Q : Oscillator)

/-- Mean number of excitations of a single oscillator. -/
def occupation (β : ℝ) : ℝ := ∑' n, weight Q β n * (n : ℝ)

/-- Canonical mean of the eigenvalues of the self-adjoint oscillator Hamiltonian. -/
def meanEnergy (β : ℝ) : ℝ := ∑' n, weight Q β n * Q.energy n

variable {β : ℝ}

private theorem occupation_series (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * (n : ℝ)) (ratio Q β / (1 - ratio Q β)) := by
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (ratio_norm_lt_one Q hβ)).mul_left
    (1 - ratio Q β)
  have hp := sub_pos.mpr (ratio_lt_one Q hβ)
  have he : (1 - ratio Q β) * (ratio Q β / (1 - ratio Q β) ^ 2) =
      ratio Q β / (1 - ratio Q β) := by field_simp
  rw [he] at hs
  exact hs.congr_fun fun n => by rw [weight_eq Q hβ]; ring

theorem occupation_hasSum (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * (n : ℝ)) (occupation Q β) :=
  (occupation_series Q hβ).summable.hasSum

theorem occupation_eq (hβ : 0 < β) :
    occupation Q β = ratio Q β / (1 - ratio Q β) :=
  (occupation_series Q hβ).tsum_eq

theorem occupation_pos (hβ : 0 < β) : 0 < occupation Q β := by
  rw [occupation_eq Q hβ]
  exact div_pos (ratio_pos Q β) (sub_pos.mpr (ratio_lt_one Q hβ))

theorem occupation_exp (hβ : 0 < β) :
    occupation Q β = 1 / (Real.exp (β * spacing Q) - 1) := by
  have h := Real.exp_pos (β * spacing Q)
  have h₁ := Real.one_lt_exp_iff.mpr (mul_pos hβ (spacing_pos Q))
  rw [occupation_eq Q hβ, ratio, neg_mul, Real.exp_neg]
  field_simp

private theorem energy_series (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * Q.energy n)
      (spacing Q * (occupation Q β + 1 / 2)) := by
  have h₀ := (weight_hasSum Q hβ).div_const 2
  exact (((occupation_hasSum Q hβ).add h₀).mul_left (spacing Q)).congr_fun fun n => by
    rw [level_eq]
    ring

theorem meanEnergy_hasSum (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * Q.energy n) (meanEnergy Q β) :=
  (energy_series Q hβ).summable.hasSum

theorem meanEnergy_occupation (hβ : 0 < β) :
    meanEnergy Q β = spacing Q * (occupation Q β + 1 / 2) :=
  (energy_series Q hβ).tsum_eq

/-- Planck's oscillator formula at positive inverse temperature. -/
theorem meanEnergy_eq (hβ : 0 < β) :
    meanEnergy Q β = spacing Q * (1 / 2 + 1 / (Real.exp (β * spacing Q) - 1)) := by
  rw [meanEnergy_occupation Q hβ, occupation_exp Q hβ, add_comm]

theorem above_ground (hβ : 0 < β) :
    meanEnergy Q β - Q.energy 0 = spacing Q / (Real.exp (β * spacing Q) - 1) := by
  rw [meanEnergy_eq Q hβ, level_eq]
  push_cast
  ring

theorem ground_lt_meanEnergy (hβ : 0 < β) : Q.energy 0 < meanEnergy Q β := by
  rw [← sub_pos, above_ground Q hβ]
  exact div_pos (spacing_pos Q)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ (spacing_pos Q))))

/-- Exact omitted energy if the sum starts at excitation N. The probabilities
retain their normalization on the full spectrum. -/
theorem energy_tail (hβ : 0 < β) (N : ℕ) :
    HasSum (fun n => weight Q β (n + N) * Q.energy (n + N))
      (ratio Q β ^ N * (meanEnergy Q β + N * spacing Q)) := by
  have h := (weight_hasSum Q hβ).mul_right (N * spacing Q)
  rw [one_mul] at h
  exact (((meanEnergy_hasSum Q hβ).add h).mul_left (ratio Q β ^ N)).congr_fun fun n => by
    rw [weight_eq Q hβ, weight_eq Q hβ, level_eq, level_eq, Nat.cast_add, pow_add]
    ring

theorem meanEnergy_cutoff (hβ : 0 < β) (N : ℕ) :
    ∑ n ∈ Finset.range N, weight Q β n * Q.energy n =
      meanEnergy Q β - ratio Q β ^ N * (meanEnergy Q β + N * spacing Q) := by
  have he := (energy_tail Q hβ N).unique
    ((hasSum_nat_add_iff' N).mpr (meanEnergy_hasSum Q hβ))
  rw [he, sub_sub_cancel]

end QM.Planck
