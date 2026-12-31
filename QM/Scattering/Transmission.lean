module

public import QM.Scattering.Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transmission and reflection

The exterior wave numbers are equal. Dividing each outgoing squared
amplitude by the incident squared amplitude therefore gives the flux ratio.
The transmitted amplitude in the matching convention is one.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering.Problem

open Set

variable (P : Problem)

theorem reflected_sq :
    ‖P.reflected‖ ^ 2 = (P.contrast * P.modes.S P.width) ^ 2 := by
  rw [Complex.sq_norm]
  simp [reflected, Complex.normSq_apply]
  ring

theorem incident_sq :
    ‖P.incident‖ ^ 2 =
      P.modes.C P.width ^ 2 + ((P.contrast - P.k) * P.modes.S P.width) ^ 2 := by
  rw [Complex.sq_norm]
  simp [incident, Complex.normSq_apply]
  ring

/-- Symbolic flux balance follows from the Wronskian of the interior modes. -/
theorem incident_balance : ‖P.incident‖ ^ 2 = ‖P.reflected‖ ^ 2 + 1 := by
  rw [P.incident_sq, P.reflected_sq]
  linear_combination P.modes.invariant P.width + (P.modes.S P.width) ^ 2 * P.q_eq

theorem incident_sq_pos : 0 < ‖P.incident‖ ^ 2 := by
  rw [P.incident_balance]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one

theorem incident_ne_zero : P.incident ≠ 0 := by
  intro h
  have he := P.incident_sq_pos
  simp [h] at he

def reflection : ℝ := ‖P.reflected‖ ^ 2 / ‖P.incident‖ ^ 2

def transmission : ℝ := 1 / ‖P.incident‖ ^ 2

theorem reflection_add_transmission : P.reflection + P.transmission = 1 := by
  rw [reflection, transmission, ← add_div, ← P.incident_balance, div_self P.incident_sq_pos.ne']

theorem reflection_nonneg : 0 ≤ P.reflection := div_nonneg (sq_nonneg _) P.incident_sq_pos.le

theorem transmission_pos : 0 < P.transmission := div_pos zero_lt_one P.incident_sq_pos

theorem transmission_le_one : P.transmission ≤ 1 := by
  linarith [P.reflection_add_transmission, P.reflection_nonneg]

theorem reflection_lt_one : P.reflection < 1 := by
  linarith [P.reflection_add_transmission, P.transmission_pos]

/-- All regimes use the same normalized interior solution S. -/
theorem transmission_modes :
    P.transmission = (1 + P.contrast ^ 2 * P.modes.S P.width ^ 2)⁻¹ := by
  rw [transmission, P.incident_balance, P.reflected_sq, mul_pow, one_div, add_comm]

theorem transmission_eq_one_iff :
    P.transmission = 1 ↔ P.Q.V₀ = 0 ∨ P.modes.S P.width = 0 := by
  rw [P.transmission_modes]
  simp [contrast_eq, P.Q.m_ne_zero, P.hbar_pos.ne', P.k_pos.ne']

/-! ## Below the barrier -/

def tunnelFactor : ℝ := P.Q.V₀ ^ 2 / (4 * P.E * (P.Q.V₀ - P.E))

/-- Vary width without changing energy, height, mass or ℏ. -/
def tunneling (a : ℝ) : ℝ := (1 + P.tunnelFactor * Real.sinh (P.κ * a) ^ 2)⁻¹

theorem tunnelFactor_pos (h : P.E < P.Q.V₀) : 0 < P.tunnelFactor :=
  div_pos (pow_pos (P.energy_pos.trans h) 2)
    (mul_pos (mul_pos (by norm_num) P.energy_pos) (sub_pos.mpr h))

theorem transmission_tunneling (h : P.E < P.Q.V₀) :
    P.transmission = P.tunneling P.width := by
  rw [P.transmission_modes, P.modes_below h]
  change (1 + P.contrast ^ 2 * (Real.sinh (P.κ * P.width) / P.κ) ^ 2)⁻¹ = _
  rw [P.contrast_sq, div_pow (Real.sinh _), P.κ_sq h, q, tunneling, tunnelFactor]
  congr 2
  field_simp [P.hbar_pos.ne', P.Q.m_ne_zero, P.energy_pos.ne', (sub_pos.mpr h).ne']
  ring

/-- Textbook transmission formula for a finite barrier above the incident energy. -/
theorem transmission_below (h : P.E < P.Q.V₀) :
    P.transmission =
      (1 + P.Q.V₀ ^ 2 * Real.sinh (P.κ * P.width) ^ 2 /
        (4 * P.E * (P.Q.V₀ - P.E)))⁻¹ := by
  rw [P.transmission_tunneling h, tunneling, tunnelFactor, div_mul_eq_mul_div]

@[simp] theorem tunneling_zero : P.tunneling 0 = 1 := by
  simp [tunneling]

theorem tunneling_strictAnti (h : P.E < P.Q.V₀) : StrictAntiOn P.tunneling (Ici 0) := by
  intro a ha b hb hab
  have hf := P.tunnelFactor_pos h
  have hk := P.κ_pos h
  have hpos (x : ℝ) : 0 < 1 + P.tunnelFactor * Real.sinh (P.κ * x) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hf.le (sq_nonneg _))
  have hs (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sinh (P.κ * x) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le hx)
  have hslt : Real.sinh (P.κ * a) ^ 2 < Real.sinh (P.κ * b) ^ 2 :=
    (sq_lt_sq₀ (hs a ha) (hs b hb)).mpr (Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hab hk))
  apply (inv_lt_inv₀ (hpos b) (hpos a)).mpr
  linarith [mul_lt_mul_of_pos_left hslt hf]

theorem transmission_lt_one_below (h : P.E < P.Q.V₀) : P.transmission < 1 := by
  rw [P.transmission_tunneling h, ← P.tunneling_zero]
  exact P.tunneling_strictAnti h (mem_Ici.mpr le_rfl) (mem_Ici.mpr P.width_pos.le) P.width_pos

theorem reflection_pos_below (h : P.E < P.Q.V₀) : 0 < P.reflection := by
  linarith [P.reflection_add_transmission, P.transmission_lt_one_below h]

/-! ## Threshold and resonances -/

/-- At E=V₀ the interior solution is affine. No division by a vanishing wave number occurs. -/
theorem transmission_threshold (h : P.E = P.Q.V₀) :
    P.transmission = (1 + P.Q.m * P.Q.V₀ * P.width ^ 2 / (2 * P.hbar ^ 2))⁻¹ := by
  rw [P.transmission_modes, P.modes_threshold h]
  change (1 + P.contrast ^ 2 * P.width ^ 2)⁻¹ = _
  rw [P.contrast_sq, ← h]
  congr 2
  field_simp [P.hbar_pos.ne', P.energy_pos.ne']

/-- Over the barrier, interference replaces the hyperbolic sine by a sine. -/
theorem transmission_above (h : P.Q.V₀ < P.E) :
    P.transmission = (1 + P.Q.V₀ ^ 2 * Real.sin (P.p * P.width) ^ 2 /
      (4 * P.E * (P.E - P.Q.V₀)))⁻¹ := by
  rw [P.transmission_modes, P.modes_above h]
  change (1 + P.contrast ^ 2 * (Real.sin (P.p * P.width) / P.p) ^ 2)⁻¹ = _
  rw [P.contrast_sq, div_pow (Real.sin _), P.p_sq h]
  congr 2
  field_simp [P.hbar_pos.ne', P.Q.m_ne_zero, P.energy_pos.ne', (sub_pos.mpr h).ne']
  ring

theorem resonance_iff (h : P.Q.V₀ < P.E) (hv : P.Q.V₀ ≠ 0) :
    P.transmission = 1 ↔ ∃ n : ℤ, (n : ℝ) * Real.pi = P.p * P.width := by
  rw [P.transmission_eq_one_iff, P.modes_above h, or_iff_right hv]
  change Real.sin (P.p * P.width) / P.p = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (P.p_pos h).ne', Real.sin_eq_zero_iff]

theorem resonance (h : P.Q.V₀ < P.E) (n : ℕ) (hn : P.p * P.width = n * Real.pi) :
    P.transmission = 1 ∧ P.reflection = 0 := by
  have he : P.transmission = 1 := by
    rw [P.transmission_above h, hn, Real.sin_nat_mul_pi]
    simp
  exact ⟨he, by linarith [P.reflection_add_transmission]⟩

end QM.Scattering.Problem
end
