module

public import QM.Adiabatic.Scaled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The maximum excitation on one run

For a long enough runtime the sine in the exact solution reaches one.
Consequently the uniform inverse-square rate is sharp when θ is nonzero.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin Filter
open scoped Topology

def totalAngle (ω θ τ : ℝ) : ℝ := Real.sqrt (θ ^ 2 + (τ * ω) ^ 2)

def envelope (ω θ τ : ℝ) : ℝ := θ ^ 2 / (θ ^ 2 + (τ * ω) ^ 2)

theorem totalAngle_eq (ω θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    frequency ω (θ / τ) * τ = totalAngle ω θ τ := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hτ.le) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_mul, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 hτ.ne'), mul_pow, mul_comm (ω ^ 2)]

theorem totalAngle_lower (ω θ τ : ℝ) : τ * ω ≤ totalAngle ω θ τ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem transition_exact {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    transition ω θ τ s v = envelope ω θ τ * Real.sin (totalAngle ω θ τ * s / 2) ^ 2 := by
  rw [transition_eq ω θ hτ, excitation_exact hw _ _ v (by simpa using hv) hn,
    ← mul_assoc, totalAngle_eq ω θ hτ,
    div_div, mul_comm τ, totalAngle_eq ω θ hτ, div_pow, totalAngle,
    Real.sq_sqrt (by positivity), envelope]

def worstCase (ω θ τ : ℝ) (v : Space) : ℝ :=
  sSup ((fun s => transition ω θ τ s v) '' Set.Icc 0 1)

theorem peak_attained {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ht : Real.pi ≤ τ * ω) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    IsGreatest ((fun s => transition ω θ τ s v) '' Set.Icc 0 1) (envelope ω θ τ) := by
  have hp := ht.trans (totalAngle_lower ω θ τ)
  have ha := Real.pi_pos.trans_le hp
  constructor
  · refine ⟨Real.pi / totalAngle ω θ τ, ⟨div_nonneg Real.pi_pos.le ha.le,
      (div_le_one ha).mpr hp⟩, ?_⟩
    dsimp only
    rw [transition_exact hw θ hτ _ v hv hn, mul_div_cancel₀ _ ha.ne', Real.sin_pi_div_two,
      one_pow, mul_one]
  · rintro _ ⟨s, _, rfl⟩
    dsimp only
    rw [transition_exact hw θ hτ _ v hv hn]
    exact mul_le_of_le_one_right (by unfold envelope; positivity) (Real.sin_sq_le_one _)

theorem worstCase_eq {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ht : Real.pi ≤ τ * ω) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    worstCase ω θ τ v = envelope ω θ τ :=
  (peak_attained hw θ hτ ht v hv hn).csSup_eq

/-- Exact coefficient in the leading uniform error over the whole run. -/
theorem worstCase_limit {ω : ℝ} (hw : 0 < ω) (θ : ℝ) (v : Space)
    (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    Tendsto (fun τ => τ ^ 2 * worstCase ω θ τ v) atTop (𝓝 ((θ / ω) ^ 2)) := by
  have hs : Tendsto (fun τ : ℝ => θ / τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun τ : ℝ => θ ^ 2 / ((θ / τ) ^ 2 + ω ^ 2)) atTop
      (𝓝 (θ ^ 2 / ((0 : ℝ) ^ 2 + ω ^ 2))) :=
    tendsto_const_nhds.div ((hs.pow 2).add_const _) (by positivity)
  rw [zero_pow (by decide : 2 ≠ 0), zero_add, ← div_pow] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Real.pi / ω)] with τ hτ ht
  rw [worstCase_eq hw θ hτ ((div_le_iff₀ hw).mp ht) v hv hn, envelope]
  field_simp

end QM.Adiabatic
end
