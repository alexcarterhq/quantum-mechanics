module

public import QM.Planck.Radiation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rayleigh–Jeans and Wien limits

At fixed positive temperature the low-frequency quotient by the
Rayleigh–Jeans spectrum and the high-frequency quotient by the Wien
spectrum both tend to one. Extending the classical approximation over
all frequencies produces a cubic divergence.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Real Set MeasureTheory Filter Topology

variable {h c k T ν : ℝ}

/-- Classical energy density from assigning kT to every mode. -/
def rayleighJeans (c k T ν : ℝ) : ℝ := (8 * π * k * T / c ^ 3) * ν ^ 2

theorem rayleighJeans_modes (hc : 0 < c) (k T : ℝ) (hν : 0 < ν) :
    rayleighJeans c k T ν = deriv (modeCount c) ν * (k * T) := by
  rw [rayleighJeans, (modeCount_deriv hc hν).deriv]
  ring

theorem rayleighJeans_ratio (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) :
    radiationDensity h c k T ν / rayleighJeans c k T ν =
      (h * ν / (k * T)) / (Real.exp (h * ν / (k * T)) - 1) := by
  rw [planck_radiation hh hc hk hT hν, rayleighJeans]
  have := Real.pi_pos
  field_simp

theorem radiationDensity_lt_classical (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) : radiationDensity h c k T ν < rayleighJeans c k T ν := by
  have hr : 0 < rayleighJeans c k T ν := by unfold rayleighJeans; positivity
  have hx := div_pos (mul_pos hh hν) (mul_pos hk hT)
  rw [← div_lt_one hr, rayleighJeans_ratio hh hc hk hT hν,
    div_lt_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)), lt_sub_iff_add_lt]
  exact Real.add_one_lt_exp hx.ne'

theorem rayleighJeans_limit (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun ν => radiationDensity h c k T ν / rayleighJeans c k T ν)
      (𝓝[>] 0) (𝓝 1) := by
  have hx : Tendsto (fun ν : ℝ => h * ν / (k * T)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero, zero_div] using (hid.const_mul h).div_const (k * T)
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      exact (div_pos (mul_pos hh hν) (mul_pos hk hT)).ne'
  refine (planck_factor_limit.comp hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact (rayleighJeans_ratio hh hc hk hT hν).symm

theorem rayleighJeans_cutoff (c k T b : ℝ) :
    ∫ ν in (0 : ℝ)..b, rayleighJeans c k T ν = (8 * π * k * T / (3 * c ^ 3)) * b ^ 3 := by
  unfold rayleighJeans
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem ultraviolet_divergence (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun b : ℝ => ∫ ν in (0 : ℝ)..b, rayleighJeans c k T ν) atTop atTop := by
  simp only [rayleighJeans_cutoff]
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop (by positivity)

theorem rayleighJeans_not_integrable (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    ¬ IntegrableOn (rayleighJeans c k T) (Ioi 0) := by
  have hu : IsUnit (8 * π * k * T / c ^ 3) := isUnit_iff_ne_zero.mpr (by positivity)
  unfold IntegrableOn rayleighJeans
  rw [integrable_const_mul_iff hu]
  simpa only [IntegrableOn, Real.rpow_natCast] using not_integrableOn_Ioi_rpow ((2 : ℕ) : ℝ)

/-- First exponential term in the high-frequency expansion. -/
def wienDensity (h c k T ν : ℝ) : ℝ :=
  (8 * π * h * ν ^ 3 / c ^ 3) * Real.exp (-(h * ν / (k * T)))

theorem wien_ratio (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) :
    radiationDensity h c k T ν / wienDensity h c k T ν =
      (1 - Real.exp (-(h * ν / (k * T))))⁻¹ := by
  rw [planck_radiation hh hc hk hT hν, wienDensity, Real.exp_neg]
  have := Real.pi_pos
  have hp := Real.exp_pos (h * ν / (k * T))
  have hx := Real.one_lt_exp_iff.mpr (div_pos (mul_pos hh hν) (mul_pos hk hT))
  field_simp

theorem wien_limit (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun ν => radiationDensity h c k T ν / wienDensity h c k T ν) atTop (𝓝 1) := by
  have hx := (tendsto_id.const_mul_atTop hh).atTop_div_const (mul_pos hk hT)
  have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx)).inv₀ (by simp)
  rw [sub_zero, inv_one] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  exact (wien_ratio hh hc hk hT hν).symm

end QM.Planck
