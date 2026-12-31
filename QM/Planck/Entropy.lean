module

public import QM.Planck.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy of a thermal oscillator

The Shannon entropy of the level distribution is an absolutely convergent
sum. It vanishes as temperature approaches zero. The factor k converts
this dimensionless entropy to physical units.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave Filter Topology

variable (Q : Oscillator) {β k T : ℝ}

/-- Dimensionless entropy, with natural logarithms. -/
def entropy (β : ℝ) : ℝ :=
  ∑' n, -weight Q β n * Real.log (weight Q β n)

def entropyAt (k T : ℝ) : ℝ := k * entropy Q (Thermal.inverseTemperature k T)

def helmholtzAt (k T : ℝ) : ℝ := energyAt Q k T - T * entropyAt Q k T

theorem log_weight (hβ : 0 < β) (n : ℕ) :
    Real.log (weight Q β n) = -β * Q.energy n - Real.log (partition Q β) := by
  rw [weight, Real.log_div (Real.exp_pos _).ne' (partition_pos Q hβ).ne', Real.log_exp]

private theorem entropy_series (hβ : 0 < β) :
    HasSum (fun n => -weight Q β n * Real.log (weight Q β n))
      (Real.log (partition Q β) + β * meanEnergy Q β) := by
  have hs := ((weight_hasSum Q hβ).mul_left (Real.log (partition Q β))).add
    ((meanEnergy_hasSum Q hβ).mul_left β)
  rw [mul_one] at hs
  exact hs.congr_fun fun n => by rw [log_weight Q hβ]; ring

theorem entropy_hasSum (hβ : 0 < β) :
    HasSum (fun n => -weight Q β n * Real.log (weight Q β n)) (entropy Q β) :=
  (entropy_series Q hβ).summable.hasSum

theorem entropy_eq (hβ : 0 < β) :
    entropy Q β = Real.log (partition Q β) + β * meanEnergy Q β :=
  (entropy_series Q hβ).tsum_eq

theorem entropy_ratio (hβ : 0 < β) :
    entropy Q β = β * spacing Q * occupation Q β - Real.log (1 - ratio Q β) := by
  rw [entropy_eq Q hβ, logPartition_eq Q hβ, meanEnergy_occupation Q hβ,
    level_eq, Nat.cast_zero]
  ring

theorem entropy_pos (hβ : 0 < β) : 0 < entropy Q β := by
  rw [entropy_ratio Q hβ]
  have h := Real.log_neg (sub_pos.mpr (ratio_lt_one Q hβ))
    (sub_lt_self 1 (ratio_pos Q β))
  exact sub_pos.mpr (h.trans (mul_pos (mul_pos hβ (spacing_pos Q)) (occupation_pos Q hβ)))

/-- The single-oscillator entropy of Planck's equation (222), with
n̄ = E/(hν) − 1/2. -/
theorem entropy_occupation (hβ : 0 < β) :
    entropy Q β = (1 + occupation Q β) * Real.log (1 + occupation Q β) -
      occupation Q β * Real.log (occupation Q β) := by
  have hp := sub_pos.mpr (ratio_lt_one Q hβ)
  have h : 1 + occupation Q β = 1 / (1 - ratio Q β) := by
    rw [occupation_eq Q hβ]
    field_simp
    ring
  have hlog : Real.log (occupation Q β) = -β * spacing Q - Real.log (1 - ratio Q β) := by
    rw [occupation_eq Q hβ, Real.log_div (ratio_pos Q β).ne' hp.ne']
    rw [show Real.log (ratio Q β) = -β * spacing Q by rw [ratio, Real.log_exp]]
  rw [entropy_ratio Q hβ, hlog,
    show Real.log (1 + occupation Q β) = -Real.log (1 - ratio Q β) by
      rw [h, Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub]]
  ring

theorem entropy_energy (hβ : 0 < β) :
    entropy Q β = (meanEnergy Q β / spacing Q + 1 / 2) *
      Real.log (meanEnergy Q β / spacing Q + 1 / 2) -
      (meanEnergy Q β / spacing Q - 1 / 2) * Real.log (meanEnergy Q β / spacing Q - 1 / 2) := by
  rw [entropy_occupation Q hβ, meanEnergy_occupation Q hβ,
    mul_div_cancel_left₀ _ (spacing_pos Q).ne', add_sub_cancel_right,
    show occupation Q β + 1 / 2 + 1 / 2 = 1 + occupation Q β by ring]

theorem entropy_deriv (hβ : 0 < β) :
    HasDerivAt (entropy Q) (-β * variance Q β) β := by
  have h := (logPartition_deriv Q hβ).add ((hasDerivAt_id' β).mul (meanEnergy_deriv Q hβ))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with b hb
  exact entropy_eq Q hb

theorem entropyAt_deriv (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (entropyAt Q k) (heatCapacity Q k T / T) T := by
  refine (((entropy_deriv Q (Thermal.inverseTemperature_pos hk hT)).comp T
    (Thermal.inverseTemperature_deriv hk hT)).const_mul k).congr_deriv ?_
  rw [heatCapacity_fluctuation Q hk hT]
  unfold Thermal.inverseTemperature
  field_simp

theorem helmholtz_partition (hk : 0 < k) (hT : 0 < T) :
    helmholtzAt Q k T = -k * T * Real.log (partition Q (Thermal.inverseTemperature k T)) := by
  rw [helmholtzAt, entropyAt, energyAt, entropy_eq Q (Thermal.inverseTemperature_pos hk hT)]
  unfold Thermal.inverseTemperature
  field_simp
  ring

theorem helmholtzAt_deriv (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (helmholtzAt Q k) (-entropyAt Q k T) T := by
  have h := energyAt_deriv Q hk hT
  rw [← heatCapacity_fluctuation Q hk hT] at h
  refine (h.sub ((hasDerivAt_id' T).mul (entropyAt_deriv Q hk hT))).congr_deriv ?_
  field_simp
  ring

theorem entropy_cold : Tendsto (entropy Q) atTop (𝓝 0) := by
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).sub (ratio_cold Q)
  have h : Tendsto (fun β => β * spacing Q * ratio Q β) atTop (𝓝 0) := by
    have hx := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const (spacing_pos Q))
    simpa only [Function.comp_def, id, pow_one, ratio, neg_mul] using hx
  have hd := (h.div hr (by simp)).sub (hr.log (by simp))
  rw [zero_div, sub_zero, Real.log_one, sub_zero] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [entropy_ratio Q hβ, occupation_eq Q hβ, Pi.div_apply, mul_div_assoc]

theorem entropy_zero_temperature (hk : 0 < k) :
    Tendsto (entropyAt Q k) (𝓝[>] 0) (𝓝 0) := by
  have h := ((entropy_cold Q).comp (Thermal.inverseTemperature_cold hk)).const_mul k
  rw [mul_zero] at h
  exact h

end QM.Planck
