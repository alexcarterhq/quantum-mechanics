module

public import QM.Planck.Variance
public import QM.Thermal.Temperature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The oscillator law of Planck and its temperature derivative

The temperature dependence is obtained from exact sums over the Hermite
spectrum. Differentiation takes place after the sums have been evaluated.
The two frequency conventions give the same quantum of energy.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave Filter Topology

variable (Q : Oscillator) {β k T : ℝ}

theorem ratio_deriv (β : ℝ) :
    HasDerivAt (ratio Q) (-(spacing Q * ratio Q β)) β := by
  refine (((hasDerivAt_id' β).neg.mul_const (spacing Q)).exp).congr_deriv ?_
  rw [ratio, Pi.neg_apply]
  ring

theorem logPartition_eq (hβ : 0 < β) :
    Real.log (partition Q β) = -β * Q.energy 0 - Real.log (1 - ratio Q β) := by
  rw [partition_eq Q hβ, Real.log_div (Real.exp_pos _).ne'
    (sub_pos.mpr (ratio_lt_one Q hβ)).ne', Real.log_exp]

/-- The negative logarithmic derivative of the partition function gives the mean energy. -/
theorem logPartition_deriv (hβ : 0 < β) :
    HasDerivAt (fun b => Real.log (partition Q b)) (-meanEnergy Q β) β := by
  have hp := sub_pos.mpr (ratio_lt_one Q hβ)
  have hd := ((hasDerivAt_id' β).neg.mul_const (Q.energy 0)).sub
    (((ratio_deriv Q β).const_sub 1).log hp.ne')
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [meanEnergy_occupation Q hβ, occupation_eq Q hβ, level_eq, Nat.cast_zero]
    ring
  · filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact logPartition_eq Q hb

theorem meanEnergy_deriv (hβ : 0 < β) :
    HasDerivAt (meanEnergy Q) (-variance Q β) β := by
  have hp := sub_pos.mpr (ratio_lt_one Q hβ)
  have hr := ratio_deriv Q β
  have hd := ((hr.div (hr.const_sub 1) hp.ne').add_const (1 / 2)).const_mul (spacing Q)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [variance_ratio Q hβ]
    ring
  · filter_upwards [Ioi_mem_nhds hβ] with b hb
    rw [meanEnergy_occupation Q hb, occupation_eq Q hb, Pi.div_apply]

/-- Absolute temperature representation, with Boltzmann constant k. -/
def energyAt (k T : ℝ) : ℝ := meanEnergy Q (Thermal.inverseTemperature k T)

def heatCapacity (k T : ℝ) : ℝ := deriv (energyAt Q k) T

theorem spacing_eq_frequency :
    spacing Q = (2 * Real.pi * Q.hbar) * (Q.omega / (2 * Real.pi)) := by
  have := Real.pi_pos
  rw [spacing]
  field_simp

theorem exponent_eq (k T : ℝ) :
    Thermal.inverseTemperature k T * spacing Q = spacing Q / (k * T) := by
  rw [Thermal.inverseTemperature, div_eq_inv_mul]

/-- Mean energy of one oscillator at positive temperature, including the zero-point term. -/
theorem planck (hk : 0 < k) (hT : 0 < T) :
    energyAt Q k T = Q.hbar * Q.omega *
      (1 / 2 + 1 / (Real.exp (Q.hbar * Q.omega / (k * T)) - 1)) := by
  rw [energyAt, meanEnergy_eq Q (Thermal.inverseTemperature_pos hk hT), exponent_eq, spacing]

/-- The term above the ground energy, in the convention of the earlier lectures. -/
theorem planck_thermal (hk : 0 < k) (hT : 0 < T) :
    energyAt Q k T - Q.energy 0 = spacing Q / (Real.exp (spacing Q / (k * T)) - 1) := by
  rw [energyAt, above_ground Q (Thermal.inverseTemperature_pos hk hT), exponent_eq]

/-- The sum of the mean energies of N identical oscillators. The frequency
convention is hν = ℏω. This step only uses additivity of the mean energies. -/
theorem planck_total (hk : 0 < k) (hT : 0 < T) (N : ℕ)
    {h ν : ℝ} (hν : h * ν = spacing Q) :
    ∑ _ ∈ Finset.range N, energyAt Q k T =
      N * (h * ν) * (1 / 2 + 1 / (Real.exp (h * ν / (k * T)) - 1)) := by
  rw [hν, Finset.sum_const, Finset.card_range, nsmul_eq_mul, energyAt,
    meanEnergy_eq Q (Thermal.inverseTemperature_pos hk hT), exponent_eq, mul_assoc]

theorem energyAt_deriv (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (energyAt Q k) (variance Q (Thermal.inverseTemperature k T) / (k * T ^ 2)) T := by
  refine ((meanEnergy_deriv Q (Thermal.inverseTemperature_pos hk hT)).comp T
    (Thermal.inverseTemperature_deriv hk hT)).congr_deriv ?_
  rw [neg_mul_neg, div_eq_mul_inv]

theorem heatCapacity_fluctuation (hk : 0 < k) (hT : 0 < T) :
    heatCapacity Q k T = variance Q (Thermal.inverseTemperature k T) / (k * T ^ 2) :=
  (energyAt_deriv Q hk hT).deriv

theorem heatCapacity_pos (hk : 0 < k) (hT : 0 < T) : 0 < heatCapacity Q k T := by
  rw [heatCapacity_fluctuation Q hk hT]
  exact div_pos (variance_pos Q (Thermal.inverseTemperature_pos hk hT))
    (mul_pos hk (pow_pos hT _))

theorem heatCapacity_eq (hk : 0 < k) (hT : 0 < T) :
    heatCapacity Q k T = k * ((spacing Q / (k * T)) ^ 2 * Real.exp (-(spacing Q / (k * T))) /
      (1 - Real.exp (-(spacing Q / (k * T)))) ^ 2) := by
  have hp := sub_pos.mpr (ratio_lt_one Q (Thermal.inverseTemperature_pos hk hT))
  rw [heatCapacity_fluctuation Q hk hT, variance_ratio Q (Thermal.inverseTemperature_pos hk hT),
    ← exponent_eq, ← neg_mul, ← ratio, exponent_eq]
  field_simp

theorem energyAt_strictMono (hk : 0 < k) : StrictMonoOn (energyAt Q k) (Set.Ioi 0) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun t ht => (energyAt_deriv Q hk ht).continuousAt.continuousWithinAt)
    (f' := heatCapacity Q k)
  · intro t ht
    have h := energyAt_deriv Q hk (interior_subset ht)
    rw [← heatCapacity_fluctuation Q hk (interior_subset ht)] at h
    exact h.hasDerivWithinAt
  · exact fun _ ht => heatCapacity_pos Q hk (interior_subset ht)

end QM.Planck
