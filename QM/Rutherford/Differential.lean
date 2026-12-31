module

public import QM.Rutherford.Amplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Differential scattering and the Rutherford formula
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open Filter
open scoped Topology Real

theorem phase_power_norm {u : ℝ} (hu : 0 < u) (η : ℝ) :
    ‖(u : ℂ)^(-Complex.I * (η : ℂ))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

theorem amplitude_norm {ρ : ℝ} (hr : 0 < ρ) (η : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖amplitude ρ η u‖ = |η| / (2 * ρ * u) := by
  rw [amplitude_eq hr η hu,norm_mul,norm_mul,partialS_norm,phase_power_norm hu,
    mul_one,mul_one,norm_div,norm_neg,norm_mul,norm_mul]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hu]

/-- Differential cross section as a function of the shifted coordinate
u = sin²(θ/2). A nonforward observation has u > 0. -/
def differential (ρ η u : ℝ) : ℝ := ‖amplitude ρ η u‖^2

theorem differential_eq {ρ : ℝ} (hr : 0 < ρ) (η : ℝ) {u : ℝ} (hu : 0 < u) :
    differential ρ η u = (η / (2 * ρ * u))^2 := by
  rw [differential,amplitude_norm hr η hu,div_pow,sq_abs,div_pow]

theorem sign_invariant {ρ : ℝ} (hr : 0 < ρ) (η : ℝ) {u : ℝ} (hu : 0 < u) :
    differential ρ (-η) u = differential ρ η u := by
  rw [differential_eq hr _ hu,differential_eq hr _ hu,neg_div,neg_sq]

def shiftAngle (θ : ℝ) : ℝ := Real.sin (θ/2)^2

theorem shiftAngle_eq (θ : ℝ) : shiftAngle θ = (1 - Real.cos θ)/2 := by
  unfold shiftAngle
  have hc := Real.cos_two_mul' (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc
  linarith [Real.sin_sq_add_cos_sq (θ/2)]

theorem shiftAngle_pos {θ : ℝ} (ht : 0 < θ) (hp : θ ≤ π) : 0 < shiftAngle θ :=
  pow_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos ht) (by linarith)) _

/-- Rutherford differential cross section at fixed wave number. -/
theorem rutherford {ρ : ℝ} (hr : 0 < ρ) (η : ℝ) {θ : ℝ} (ht : 0 < θ) (hp : θ ≤ π) :
    differential ρ η (shiftAngle θ) = η^2 / (4 * ρ^2 * Real.sin (θ/2)^4) := by
  rw [differential_eq hr _ (shiftAngle_pos ht hp),div_pow,shiftAngle]
  ring

/-- With energy E = aρ² and η = −k/(2aρ), the mass and ℏ drop out
of the formula expressed in terms of kinetic energy. -/
theorem rutherford_energy (k : ℝ) {a ρ : ℝ} (ha : 0 < a) (hr : 0 < ρ)
    {θ : ℝ} (ht : 0 < θ) (hp : θ ≤ π) :
    differential ρ (-k/(2*a*ρ)) (shiftAngle θ) =
      (k / (4 * (a*ρ^2)))^2 / Real.sin (θ/2)^4 := by
  rw [rutherford hr _ ht hp]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (half_pos ht) (by linarith : θ/2 < π)
  field_simp
  ring

end QM.Rutherford
