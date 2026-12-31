module

public import QM.Planck.Temperature
public import QM.Thermal.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cold and hot limits on the infinite oscillator ladder

At zero temperature the ground level retains its zero-point energy.
At high temperature each finite set of levels loses all its mass, while
the mean energy approaches the equipartition scale kT in relative terms.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave Filter Topology

variable (Q : Oscillator) {k : ℝ}

theorem ratio_cold : Tendsto (ratio Q) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (spacing_pos Q))
  unfold ratio
  simpa only [Function.comp_def, id, neg_mul] using h

theorem ground_weight_cold : Tendsto (fun β => weight Q β 0) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (ratio_cold Q)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [weight_eq Q hβ, pow_zero, mul_one]

theorem occupation_cold : Tendsto (occupation Q) atTop (𝓝 0) := by
  have h := (ratio_cold Q).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (ratio_cold Q)) (by simp)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (occupation_eq Q hβ).symm

theorem meanEnergy_cold : Tendsto (meanEnergy Q) atTop (𝓝 (Q.energy 0)) := by
  rw [level_eq, Nat.cast_zero]
  refine (((occupation_cold Q).add_const (1 / 2)).const_mul (spacing Q)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (meanEnergy_occupation Q hβ).symm

theorem zero_temperature (hk : 0 < k) :
    Tendsto (energyAt Q k) (𝓝[>] 0) (𝓝 (Q.energy 0)) :=
  (meanEnergy_cold Q).comp (Thermal.inverseTemperature_cold hk)

theorem exponent_cold (hk : 0 < k) :
    Tendsto (fun T => spacing Q / (k * T)) (𝓝[>] 0) atTop := by
  simp only [← exponent_eq]
  exact (Thermal.inverseTemperature_cold hk).atTop_mul_const (spacing_pos Q)

theorem heatCapacity_zero (hk : 0 < k) :
    Tendsto (heatCapacity Q k) (𝓝[>] 0) (𝓝 0) := by
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div
    (hd.pow 2) (by simp)).const_mul k).comp (exponent_cold Q hk)
  rw [zero_div, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (heatCapacity_eq Q hk hT).symm

theorem exponent_hot (hk : 0 < k) :
    Tendsto (fun T => spacing Q / (k * T)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hk)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (div_pos (spacing_pos Q) (mul_pos hk hT)).ne'

theorem ratio_hot (hk : 0 < k) :
    Tendsto (fun T => ratio Q (Thermal.inverseTemperature k T)) atTop (𝓝 1) := by
  have h := (Real.continuous_exp.tendsto _).comp
    ((Thermal.inverseTemperature_hot hk).neg.mul_const (spacing Q))
  simpa only [Function.comp_def, neg_zero, zero_mul, Real.exp_zero, ratio] using h

/-- Probability escapes every fixed finite cutoff. There is no uniform law on ℕ. -/
theorem cutoff_hot (hk : 0 < k) (N : ℕ) :
    Tendsto (fun T => ∑ n ∈ Finset.range N, weight Q (Thermal.inverseTemperature k T) n)
      atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((ratio_hot Q hk).pow N)
  rw [one_pow, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (weight_cutoff Q (Thermal.inverseTemperature_pos hk hT) N).symm

/-- The dimensionless Planck factor tends to one at zero argument. -/
theorem planck_factor_limit :
    Tendsto (fun x : ℝ => x / (Real.exp x - 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul, ← div_eq_inv_mul] at h
  simpa only [inv_div, inv_one] using h.inv₀ one_ne_zero

theorem equipartition (hk : 0 < k) :
    Tendsto (fun T => energyAt Q k T / (k * T)) atTop (𝓝 1) := by
  have hx := exponent_hot Q hk
  have h := ((hx.mono_right nhdsWithin_le_nhds).div_const 2).add
    (planck_factor_limit.comp hx)
  rw [zero_div, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, energyAt, meanEnergy_eq Q (Thermal.inverseTemperature_pos hk hT),
    exponent_eq]
  ring

theorem energyAt_hot (hk : 0 < k) : Tendsto (energyAt Q k) atTop atTop := by
  have h := (tendsto_id.const_mul_atTop hk).atTop_mul_pos one_pos (equipartition Q hk)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact mul_div_cancel₀ _ (mul_pos hk hT).ne'

theorem heatCapacity_hot (hk : 0 < k) :
    Tendsto (heatCapacity Q k) atTop (𝓝 k) := by
  have hx := exponent_hot Q hk
  have he := (Real.continuous_exp.tendsto 0).comp (hx.mono_right nhdsWithin_le_nhds)
  have h := (((planck_factor_limit.comp hx).pow 2).mul he).const_mul k
  rw [Real.exp_zero, one_pow, mul_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, heatCapacity_fluctuation Q hk hT,
    variance_eq Q (Thermal.inverseTemperature_pos hk hT),
    occupation_exp Q (Thermal.inverseTemperature_pos hk hT), exponent_eq]
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (spacing_pos Q) (mul_pos hk hT)))
  field_simp
  ring

end QM.Planck
