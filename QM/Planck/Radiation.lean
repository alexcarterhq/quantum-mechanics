module

public import QM.Planck.Limits
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Planck radiation in the continuum mode model

Take two transverse polarizations, spatial frequencies ξ in cycles per
unit length, one mode per unit spatial-frequency volume and polarization
per unit physical volume, and the dispersion relation ν = c ‖ξ‖.
Subtract the ground energy of each oscillator before summing radiation.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Wave Real MeasureTheory Filter Topology

variable {h c k T ν : ℝ}

/-- Cumulative number of modes per unit volume in the continuum model. -/
def modeCount (c ν : ℝ) : ℝ :=
  2 * volume.real {ξ : EuclideanSpace ℝ (Fin 3) | c * ‖ξ‖ < ν}

theorem modeCount_eq (hc : 0 < c) (hν : 0 ≤ ν) :
    modeCount c ν = 8 * π * ν ^ 3 / (3 * c ^ 3) := by
  have he : {ξ : EuclideanSpace ℝ (Fin 3) | c * ‖ξ‖ < ν} =
      Metric.ball 0 (ν / c) := by
    ext ξ
    rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, lt_div_iff₀ hc, mul_comm c]
  rw [modeCount, he, measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_nonneg hν hc.le),
    ENNReal.toReal_ofReal (by positivity)]
  ring1

/-- Mode density with respect to ordinary frequency, including both polarizations. -/
theorem modeCount_deriv (hc : 0 < c) (hν : 0 < ν) :
    HasDerivAt (modeCount c) (8 * π * ν ^ 2 / c ^ 3) ν := by
  have hd := (((hasDerivAt_id' ν).pow 3).const_mul (8 * π)).div_const (3 * c ^ 3)
  refine (hd.congr_deriv (by norm_num; ring1)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hν] with x hx
  exact modeCount_eq hc (le_of_lt hx)

/-- Representative oscillator for frequency ν. The mass does not enter its level energies. -/
def modeOscillator (hh : 0 < h) (hν : 0 < ν) : Oscillator where
  mass := 1
  mass_pos := one_pos
  hbar := h / (2 * π)
  hbar_pos := div_pos hh (by positivity)
  omega := 2 * π * ν
  omega_pos := by positivity

theorem mode_spacing (hh : 0 < h) (hν : 0 < ν) :
    spacing (modeOscillator hh hν) = h * ν := by
  dsimp only [spacing, modeOscillator]
  have := Real.pi_pos
  field_simp

/-- Thermal energy per mode. Use zero outside the positive frequency and action range. -/
def modeEnergy (h k T ν : ℝ) : ℝ :=
  if hp : 0 < h ∧ 0 < ν then
    let Q := modeOscillator hp.1 hp.2
    energyAt Q k T - Q.energy 0
  else 0

theorem modeEnergy_eq (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) (hν : 0 < ν) :
    modeEnergy h k T ν = h * ν / (Real.exp (h * ν / (k * T)) - 1) := by
  rw [modeEnergy, dite_eq_left ⟨hh, hν⟩]
  dsimp only
  rw [planck_thermal _ hk hT, mode_spacing]

theorem modeEnergy_of_spacing (Q : Oscillator) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) (he : spacing Q = h * ν) :
    modeEnergy h k T ν = energyAt Q k T - Q.energy 0 := by
  rw [modeEnergy_eq hh hk hT hν, planck_thermal Q hk hT, he]

/-- Thermal energy density per unit ordinary frequency, both polarizations. -/
def radiationDensity (h c k T ν : ℝ) : ℝ :=
  deriv (modeCount c) ν * modeEnergy h k T ν

/-- Frequency radiance in a single polarization for an isotropic field. -/
def radiance (h c k T ν : ℝ) : ℝ :=
  c * radiationDensity h c k T ν / (8 * π)

/-- Planck's equation (275), unpolarized spectral energy density. -/
theorem planck_radiation (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) :
    radiationDensity h c k T ν =
      8 * π * h * ν ^ 3 / c ^ 3 / (Real.exp (h * ν / (k * T)) - 1) := by
  rw [radiationDensity, (modeCount_deriv hc hν).deriv, modeEnergy_eq hh hk hT hν]
  ring1

theorem radiationDensity_pos (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) : 0 < radiationDensity h c k T ν := by
  rw [planck_radiation hh hc hk hT hν]
  exact div_pos (by positivity)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hh hν) (mul_pos hk hT))))

/-- Planck's equation (274), single-polarization spectral radiance. -/
theorem planck_radiance (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) :
    radiance h c k T ν = h * ν ^ 3 / c ^ 2 / (Real.exp (h * ν / (k * T)) - 1) := by
  rw [radiance, planck_radiation hh hc hk hT hν]
  have := Real.pi_pos
  field_simp

/-- The frequency integral uses the Planck kernel with scale h/(kT). -/
theorem radiationDensity_kernel (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) :
    radiationDensity h c k T ν =
      (8 * π * h / c ^ 3) * (ν ^ 3 / (Real.exp (h / (k * T) * ν) - 1)) := by
  rw [planck_radiation hh hc hk hT hν, div_mul_eq_mul_div h (k * T) ν]
  ring1

end QM.Planck
