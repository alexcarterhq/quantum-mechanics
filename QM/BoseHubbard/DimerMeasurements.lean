module

public import QM.BoseHubbard.DimerFlow
public import QM.Boson.Ports
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimer counting probabilities

Only the left mode is measured. On the two-particle sector this
distinguishes all three configurations by a single number observable.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

theorem phase_weight (h : Hbar) (E t : ℝ) (k : ℕ) (v : Space Mode) :
    Projective.weight (modeEvent 0 k) (Spectral.phase h E t • v) =
      Projective.weight (modeEvent 0 k) v := by
  rw [Projective.weight, Projective.weight, map_smul, norm_smul, Spectral.phase_norm, one_mul]

theorem single_weight (x y z : ℂ) :
    Projective.weight (modeEvent 0 1) (state x y z : Space Mode) = ‖x‖ ^ 2 := by
  rw [Projective.weight, expanded]
  have hl : bothLeft 0 = 2 := by norm_num [bothLeft]
  have hr : bothRight 0 = 0 := by norm_num [bothRight, up, Pi.single_apply]
  have hm : oneEach 0 = 1 := by norm_num [oneEach, up, Pi.single_apply]
  simp [modeEvent_ket, hl, hr, hm, norm_smul, norm_ket]

theorem left_weight (x y z : ℂ) :
    Projective.weight (modeEvent 0 2) (state x y z : Space Mode) = ‖y + z‖ ^ 2 / 2 := by
  rw [Projective.weight, expanded]
  have hl : bothLeft 0 = 2 := by norm_num [bothLeft]
  have hr : bothRight 0 = 0 := by norm_num [bothRight, up, Pi.single_apply]
  have hm : oneEach 0 = 1 := by norm_num [oneEach, up, Pi.single_apply]
  simp [modeEvent_ket, hl, hr, hm, norm_smul, norm_ket, mul_pow, b_norm_sq]
  ring

theorem right_weight (x y z : ℂ) :
    Projective.weight (modeEvent 0 0) (state x y z : Space Mode) = ‖y - z‖ ^ 2 / 2 := by
  rw [Projective.weight, expanded]
  have hl : bothLeft 0 = 2 := by norm_num [bothLeft]
  have hr : bothRight 0 = 0 := by norm_num [bothRight, up, Pi.single_apply]
  have hm : oneEach 0 = 1 := by norm_num [oneEach, up, Pi.single_apply]
  simp [modeEvent_ket, hl, hr, hm, norm_smul, norm_ket, mul_pow, b_norm_sq]
  ring

theorem larger_weight (x y z : ℂ) (k : ℕ) (hk : 2 < k) :
    Projective.weight (modeEvent 0 k) (state x y z : Space Mode) = 0 := by
  rw [Projective.weight, expanded]
  have hl : bothLeft 0 ≠ k := by norm_num [bothLeft]; omega
  have hr : bothRight 0 ≠ k := by norm_num [bothRight, up, Pi.single_apply]; omega
  have hm : oneEach 0 ≠ k := by norm_num [oneEach, up, Pi.single_apply]; omega
  simp [modeEvent_ket, hl, hr, hm]

/-- Probability for two initially separated particles to occupy the same site. -/
def pairChance (h : Hbar) (J U t : ℝ) : ℝ :=
  16 * J ^ 2 / (U ^ 2 + 16 * J ^ 2) * Real.sin (angle h (gap J U) t) ^ 2

theorem mix_sq (h : Hbar) (J U t : ℝ) :
    ‖mix h J U t‖ ^ 2 = pairChance h J U t := by
  rw [mix, sineI, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul,
    mul_pow, div_pow, mul_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, gap_sq, Complex.norm_ofNat,
    pairChance]
  ring

theorem staySep_sq (h : Hbar) (J U t : ℝ) :
    ‖staySep h J U t‖ ^ 2 = 1 - pairChance h J U t := by
  have hn : ‖flow h J U t (ket oneEach)‖ ^ 2 = 1 := by
    rw [flow, BoseHubbard.evolve, Spectral.norm_evolve, norm_ket, one_pow]
  rw [flow_separated, norm_smul, Spectral.phase_norm, one_mul, state_norm_sq, mix_sq,
    norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hn
  exact eq_sub_of_add_eq hn

/-- Coincidence probability and both double-count probabilities
after starting with one boson at each site. -/
theorem separated_statistics (h : Hbar) (J U t : ℝ) :
    Projective.weight (modeEvent 0 1) (flow h J U t (ket oneEach)) = 1 - pairChance h J U t ∧
    Projective.weight (modeEvent 0 2) (flow h J U t (ket oneEach)) = pairChance h J U t / 2 ∧
    Projective.weight (modeEvent 0 0) (flow h J U t (ket oneEach)) = pairChance h J U t / 2 := by
  simp only [flow_separated, phase_weight, single_weight, left_weight, right_weight,
    staySep_sq, add_zero, sub_zero, mix_sq, and_self]

/-- Initially both particles on the left. The interference of the
even and odd parts determines the pair transfer probability. -/
theorem left_statistics (h : Hbar) (J U t : ℝ) :
    Projective.weight (modeEvent 0 1) (flow h J U t (ket bothLeft)) = pairChance h J U t / 2 ∧
    Projective.weight (modeEvent 0 2) (flow h J U t (ket bothLeft)) =
      ‖stayEven h J U t + Spectral.phase h (U / 2) t‖ ^ 2 / 4 ∧
    Projective.weight (modeEvent 0 0) (flow h J U t (ket bothLeft)) =
      ‖stayEven h J U t - Spectral.phase h (U / 2) t‖ ^ 2 / 4 := by
  simp only [flow_left, phase_weight, single_weight, left_weight, right_weight,
    ← add_mul, ← sub_mul, norm_mul, mul_pow, b_norm_sq, mix_sq]
  constructor
  · ring
  constructor <;> ring

theorem pairChance_upper (h : Hbar) (J U t : ℝ) :
    pairChance h J U t ≤ 16 * J ^ 2 / (U ^ 2 + 16 * J ^ 2) := by
  exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)

/-- The time-independent upper bound is attained for every nonzero gap. -/
theorem pairChance_peak (h : Hbar) (J U : ℝ) (hg : gap J U ≠ 0) :
    pairChance h J U (Real.pi * h.val / gap J U) =
      16 * J ^ 2 / (U ^ 2 + 16 * J ^ 2) := by
  have hp := h.property.ne'
  have ha : angle h (gap J U) (Real.pi * h.val / gap J U) = Real.pi / 2 := by
    rw [angle]
    field_simp
  rw [pairChance, ha, Real.sin_pi_div_two, one_pow, mul_one]

theorem pairChance_signs (h : Hbar) (J U t : ℝ) :
    pairChance h (-J) U t = pairChance h J U t ∧
    pairChance h J (-U) t = pairChance h J U t ∧
    pairChance h J U (-t) = pairChance h J U t := by
  simp [pairChance, gap, angle, neg_div]

/-- Suppression uniform in time for strong repulsion and strong attraction. -/
theorem pairChance_bound (h : Hbar) (J U t : ℝ) (hu : U ≠ 0) :
    pairChance h J U t ≤ 16 * J ^ 2 / U ^ 2 := by
  refine (pairChance_upper h J U t).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero hu)
    (le_add_of_nonneg_right (by positivity))

end Dimer

end QM.BoseHubbard
end
