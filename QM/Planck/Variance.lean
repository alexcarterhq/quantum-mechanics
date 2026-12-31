module

public import QM.Planck.Mean
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy fluctuations of the oscillator

We evaluate the second moments by summing the distribution directly.
No differentiation under an infinite sum is required.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave

private theorem geometric_square {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n)
      (r / (1 - r) ^ 2 + 2 * r ^ 2 / (1 - r) ^ 3) := by
  have h := hasSum_pow_mul_geometric_of_norm_lt_one 2 hr
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial] at h
  exact h

variable (Q : Oscillator)

/-- Second central moment of the full energy distribution. -/
def variance (β : ℝ) : ℝ :=
  ∑' n, weight Q β n * (Q.energy n - meanEnergy Q β) ^ 2

variable {β : ℝ}

theorem occupation_second_moment (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * (n : ℝ) ^ 2)
      (occupation Q β + 2 * occupation Q β ^ 2) := by
  have hs := (geometric_square (ratio_norm_lt_one Q hβ)).mul_left (1 - ratio Q β)
  have hp := sub_pos.mpr (ratio_lt_one Q hβ)
  have he : (1 - ratio Q β) *
      (ratio Q β / (1 - ratio Q β) ^ 2 + 2 * ratio Q β ^ 2 / (1 - ratio Q β) ^ 3) =
      occupation Q β + 2 * occupation Q β ^ 2 := by
    rw [occupation_eq Q hβ]
    field_simp
  rw [he] at hs
  exact hs.congr_fun fun n => by rw [weight_eq Q hβ]; ring

/-- The variance of the geometric occupation law is n̄(1 + n̄). -/
theorem occupation_variance (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * ((n : ℝ) - occupation Q β) ^ 2)
      (occupation Q β * (1 + occupation Q β)) := by
  have hs := ((occupation_second_moment Q hβ).sub
    ((occupation_hasSum Q hβ).mul_right (2 * occupation Q β))).add
    ((weight_hasSum Q hβ).mul_right (occupation Q β ^ 2))
  rw [show occupation Q β + 2 * occupation Q β ^ 2 - occupation Q β * (2 * occupation Q β) +
    1 * occupation Q β ^ 2 = occupation Q β * (1 + occupation Q β) by ring] at hs
  exact hs.congr_fun fun n => by ring

private theorem variance_series (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * (Q.energy n - meanEnergy Q β) ^ 2)
      (spacing Q ^ 2 * (occupation Q β * (1 + occupation Q β))) := by
  exact ((occupation_variance Q hβ).mul_left (spacing Q ^ 2)).congr_fun fun n => by
    rw [level_eq, meanEnergy_occupation Q hβ]
    ring

theorem variance_hasSum (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * (Q.energy n - meanEnergy Q β) ^ 2) (variance Q β) :=
  (variance_series Q hβ).summable.hasSum

theorem variance_eq (hβ : 0 < β) :
    variance Q β = spacing Q ^ 2 * (occupation Q β * (1 + occupation Q β)) :=
  (variance_series Q hβ).tsum_eq

theorem variance_pos (hβ : 0 < β) : 0 < variance Q β := by
  rw [variance_eq Q hβ]
  have := spacing_pos Q
  have := occupation_pos Q hβ
  positivity

theorem variance_ratio (hβ : 0 < β) :
    variance Q β = spacing Q ^ 2 * ratio Q β / (1 - ratio Q β) ^ 2 := by
  rw [variance_eq Q hβ, occupation_eq Q hβ]
  have hp := sub_pos.mpr (ratio_lt_one Q hβ)
  field_simp
  ring

/-- A raw second moment bound for constructing the infinite-dimensional Gibbs state. -/
theorem energy_second_moment (hβ : 0 < β) :
    HasSum (fun n => weight Q β n * Q.energy n ^ 2)
      (variance Q β + meanEnergy Q β ^ 2) := by
  have hs := ((variance_hasSum Q hβ).add
    ((meanEnergy_hasSum Q hβ).mul_right (2 * meanEnergy Q β))).sub
    ((weight_hasSum Q hβ).mul_right (meanEnergy Q β ^ 2))
  rw [show variance Q β + meanEnergy Q β * (2 * meanEnergy Q β) - 1 * meanEnergy Q β ^ 2 =
    variance Q β + meanEnergy Q β ^ 2 by ring] at hs
  exact hs.congr_fun fun n => by ring

end QM.Planck
