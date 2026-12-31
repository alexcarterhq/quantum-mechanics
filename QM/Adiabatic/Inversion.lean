module

public import QM.Adiabatic.Path
public import QM.Adiabatic.Sharpness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A half-turn spin inversion

At the end of a half-turn, measuring the original down outcome measures
excitation relative to the instantaneous ground state. Two finite runtimes
exhibit exact cancellation followed by an increase in the final error.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

def finalError (ω τ : ℝ) : ℝ := prob zMinus (scaled ω Real.pi τ 1 down)

theorem finalError_eq {ω : ℝ} (hw : 0 < ω) {τ : ℝ} (hτ : 0 < τ) :
    finalError ω τ = envelope ω Real.pi τ * Real.sin (totalAngle ω Real.pi τ / 2) ^ 2 := by
  have h := transition_exact hw Real.pi hτ 1 down (by simp) norm_down
  rwa [transition, excited_half_turn, mul_one] at h

def flipTime (ω : ℝ) : ℝ := Real.sqrt 3 * Real.pi / ω

def laterTime (ω : ℝ) : ℝ := Real.sqrt 8 * Real.pi / ω

theorem flipTime_pos {ω : ℝ} (hw : 0 < ω) : 0 < flipTime ω := by
  unfold flipTime
  positivity

theorem flipTime_lt_later {ω : ℝ} (hw : 0 < ω) : flipTime ω < laterTime ω :=
  div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) Real.pi_pos) hw

theorem angle_at_flip {ω : ℝ} (hw : 0 < ω) :
    totalAngle ω Real.pi (flipTime ω) = 2 * Real.pi := by
  rw [totalAngle, flipTime, div_mul_cancel₀ _ hw.ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem angle_at_later {ω : ℝ} (hw : 0 < ω) :
    totalAngle ω Real.pi (laterTime ω) = 3 * Real.pi := by
  rw [totalAngle, laterTime, div_mul_cancel₀ _ hw.ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem flip_ket {ω : ℝ} (hw : 0 < ω) :
    scaled ω Real.pi (flipTime ω) 1 down = I • initial := by
  have hx : pauliX down = initial := by
    apply PiLp.ext
    intro i
    rw [pauliX, mat_apply]
    fin_cases i <;> simp [down, initial]
  rw [scaled, propagator, frame_scaled _ (flipTime_pos hw), effective,
    ← mul_assoc, totalAngle_eq _ _ (flipTime_pos hw),
    angle_at_flip hw, mul_one, rotation_two_pi]
  change frame Real.pi 1 (-down) = _
  rw [map_neg, frame,
    mul_one, rotation_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, hx]
  simp

theorem flip_success {ω : ℝ} (hw : 0 < ω) :
    prob (1 - zMinus) (scaled ω Real.pi (flipTime ω) 1 down) = 1 := by
  have hu : zMinus initial = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [initial]
  rw [flip_ket hw, prob_phase _ _ _ Complex.norm_I]
  change ‖initial - zMinus initial‖ ^ 2 = 1
  rw [hu, sub_zero, norm_initial, one_pow]

theorem flip_error {ω : ℝ} (hw : 0 < ω) : finalError ω (flipTime ω) = 0 := by
  rw [finalError_eq hw (flipTime_pos hw), angle_at_flip hw,
    show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]
  norm_num

theorem later_error {ω : ℝ} (hw : 0 < ω) : finalError ω (laterTime ω) = 1 / 9 := by
  have hτ := (flipTime_pos hw).trans (flipTime_lt_later hw)
  rw [finalError_eq hw hτ, angle_at_later hw,
    show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two,
    neg_sq, one_pow, mul_one, envelope, laterTime, div_mul_cancel₀ _ hw.ne', mul_pow,
    Real.sq_sqrt (by positivity)]
  have hp := Real.pi_pos.ne'
  field_simp
  ring

/-- A decaying upper bound allows isolated perfect inversions at shorter times. -/
theorem finalError_not_antitone {ω : ℝ} (hw : 0 < ω) :
    ¬ AntitoneOn (finalError ω) (Set.Ioi 0) := by
  intro h
  have h₁ := flipTime_pos hw
  have h₂ := flipTime_lt_later hw
  have hle := h h₁ (h₁.trans h₂) h₂.le
  rw [flip_error hw, later_error hw] at hle
  norm_num at hle

end QM.Adiabatic
end
