module

public import QM.Wave.Oscillator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical oscillator populations

The one-dimensional oscillator has a complete, simple Hermite spectrum.
We sum the Boltzmann weights of all these levels, including the ground state.
The cutoff error is an exact tail probability.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave

variable (Q : Oscillator)

/-- One quantum of excitation energy, in angular frequency units. -/
def spacing : ℝ := Q.hbar * Q.omega

theorem spacing_pos : 0 < spacing Q := mul_pos Q.hbar_pos Q.omega_pos

theorem spacing_eq_gap (n : ℕ) : spacing Q = Q.energy (n + 1) - Q.energy n :=
  (Q.energy_gap n).symm

theorem level_eq (n : ℕ) : Q.energy n = spacing Q * (n + 1 / 2) := by
  rw [Oscillator.energy, spacing]
  ring

theorem level_pos (n : ℕ) : 0 < Q.energy n := by
  rw [level_eq]
  exact mul_pos (spacing_pos Q) (by positivity)

/-- Successive Boltzmann weights have this constant ratio. -/
def ratio (β : ℝ) : ℝ := Real.exp (-β * spacing Q)

theorem ratio_pos (β : ℝ) : 0 < ratio Q β := Real.exp_pos _

theorem boltzmann_eq (β : ℝ) (n : ℕ) :
    Real.exp (-β * Q.energy n) = Real.exp (-β * Q.energy 0) * ratio Q β ^ n := by
  rw [ratio, ← Real.exp_natCast_mul, ← Real.exp_add, level_eq, level_eq, Nat.cast_zero]
  congr 1
  ring

/-- The physical partition function is defined by the spectral sum for β > 0. -/
def partition (β : ℝ) : ℝ := ∑' n, Real.exp (-β * Q.energy n)

/-- Canonical probability of the nth energy level at positive inverse temperature. -/
def weight (β : ℝ) (n : ℕ) : ℝ := Real.exp (-β * Q.energy n) / partition Q β

variable {β : ℝ}

theorem ratio_lt_one (hβ : 0 < β) : ratio Q β < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (spacing_pos Q))

theorem ratio_norm_lt_one (hβ : 0 < β) : ‖ratio Q β‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (ratio_pos Q β)]
  exact ratio_lt_one Q hβ

private theorem partition_series (hβ : 0 < β) :
    HasSum (fun n => Real.exp (-β * Q.energy n))
      (Real.exp (-β * Q.energy 0) / (1 - ratio Q β)) := by
  rw [div_eq_mul_inv]
  exact ((hasSum_geometric_of_lt_one (ratio_pos Q β).le (ratio_lt_one Q hβ)).mul_left
    (Real.exp (-β * Q.energy 0))).congr_fun (boltzmann_eq Q β)

theorem partition_hasSum (hβ : 0 < β) :
    HasSum (fun n => Real.exp (-β * Q.energy n)) (partition Q β) :=
  (partition_series Q hβ).summable.hasSum

/-- The infinite ladder excludes a normalized infinite-temperature or negative-temperature
canonical distribution. The totalized real infinite sum alone cannot express this fact. -/
theorem summable_iff (β : ℝ) :
    Summable (fun n => Real.exp (-β * Q.energy n)) ↔ 0 < β := by
  refine ⟨fun hs => ?_, fun hβ => (partition_hasSum Q hβ).summable⟩
  by_contra! hb
  have h : (1 : ℝ) ≤ 0 := ge_of_tendsto' hs.tendsto_atTop_zero fun n =>
    Real.one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr hb) (level_pos Q n).le)
  exact zero_lt_one.not_ge h

theorem partition_eq (hβ : 0 < β) :
    partition Q β = Real.exp (-β * Q.energy 0) / (1 - ratio Q β) :=
  (partition_series Q hβ).tsum_eq

theorem partition_pos (hβ : 0 < β) : 0 < partition Q β := by
  rw [partition_eq Q hβ]
  exact div_pos (Real.exp_pos _) (sub_pos.mpr (ratio_lt_one Q hβ))

theorem weight_pos (hβ : 0 < β) (n : ℕ) : 0 < weight Q β n :=
  div_pos (Real.exp_pos _) (partition_pos Q hβ)

theorem weight_hasSum (hβ : 0 < β) : HasSum (weight Q β) 1 := by
  have hs := (partition_hasSum Q hβ).div_const (partition Q β)
  rw [div_self (partition_pos Q hβ).ne'] at hs
  exact hs

theorem weight_eq (hβ : 0 < β) (n : ℕ) :
    weight Q β n = (1 - ratio Q β) * ratio Q β ^ n := by
  rw [weight, boltzmann_eq, partition_eq Q hβ]
  have h := sub_pos.mpr (ratio_lt_one Q hβ)
  have hp := Real.exp_pos (-β * Q.energy 0)
  field_simp

theorem weight_tail (hβ : 0 < β) (N : ℕ) :
    HasSum (fun n => weight Q β (n + N)) (ratio Q β ^ N) := by
  have hs := (weight_hasSum Q hβ).mul_right (ratio Q β ^ N)
  rw [one_mul] at hs
  exact hs.congr_fun fun n => by
    rw [weight_eq Q hβ, weight_eq Q hβ, pow_add, mul_assoc]

theorem weight_cutoff (hβ : 0 < β) (N : ℕ) :
    ∑ n ∈ Finset.range N, weight Q β n = 1 - ratio Q β ^ N := by
  have he := (weight_tail Q hβ N).unique ((hasSum_nat_add_iff' N).mpr (weight_hasSum Q hβ))
  linarith

end QM.Planck
