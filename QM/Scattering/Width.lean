module

public import QM.Scattering.Transmission
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact thin- and thick-barrier limits

For a fixed sub-barrier energy, multiplication by exp(−2κa) in both
numerator and denominator gives a finite, nonzero limiting denominator.
This identifies the prefactor of the exponential and the limiting
transmission ratio for two widths a fixed distance apart.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering.Problem

open Filter
open scoped Topology
variable (P : Problem)

private def decay (a : ℝ) : ℝ := Real.exp (-(2 * P.κ * a))

private def scaledDenom (a : ℝ) : ℝ :=
  P.decay a + P.tunnelFactor / 4 * (1 - P.decay a) ^ 2

private theorem decay_pos (a : ℝ) : 0 < P.decay a := Real.exp_pos _

private theorem scaledDenom_pos (h : P.E < P.Q.V₀) (a : ℝ) : 0 < P.scaledDenom a :=
  add_pos_of_pos_of_nonneg (P.decay_pos a)
    (mul_nonneg (div_nonneg (P.tunnelFactor_pos h).le (by norm_num)) (sq_nonneg _))

private theorem scaled_sinh (a : ℝ) :
    P.decay a * Real.sinh (P.κ * a) ^ 2 = (1 - P.decay a) ^ 2 / 4 := by
  have hd : P.decay a = ((Real.exp (P.κ * a)) ^ 2)⁻¹ := by
    rw [decay, Real.exp_neg, show 2 * P.κ * a = P.κ * a + P.κ * a by ring,
      Real.exp_add, sq]
  rw [hd, Real.sinh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos (P.κ * a)).ne']
  ring

private theorem scaled_formula (a : ℝ) : P.tunneling a = P.decay a / P.scaledDenom a := by
  have he : P.scaledDenom a =
      P.decay a * (1 + P.tunnelFactor * Real.sinh (P.κ * a) ^ 2) := by
    unfold scaledDenom
    linear_combination -P.tunnelFactor * P.scaled_sinh a
  rw [he, tunneling, ← one_div]
  simpa only [mul_one] using
    (mul_div_mul_left 1 (1 + P.tunnelFactor * Real.sinh (P.κ * a) ^ 2)
      (P.decay_pos a).ne').symm

private theorem decay_limit (h : P.E < P.Q.V₀) : Tendsto P.decay atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos zero_lt_two (P.κ_pos h)))

private theorem scaledDenom_limit (h : P.E < P.Q.V₀) :
    Tendsto P.scaledDenom atTop (𝓝 (P.tunnelFactor / 4)) := by
  have h₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hd := P.decay_limit h
  unfold scaledDenom
  simpa using! hd.add (((h₁.sub hd).pow 2).const_mul (P.tunnelFactor / 4))

theorem thin_limit (h : P.E < P.Q.V₀) : Tendsto P.tunneling (𝓝 0) (𝓝 1) := by
  have hd : ContinuousAt (fun a => 1 + P.tunnelFactor * Real.sinh (P.κ * a) ^ 2) 0 :=
    continuousAt_const.add (continuousAt_const.mul
      ((Real.continuous_sinh.continuousAt.comp (continuousAt_const.mul continuousAt_id)).pow 2))
  have hne : 1 + P.tunnelFactor * Real.sinh (P.κ * 0) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (P.tunnelFactor_pos h).le (sq_nonneg _))).ne'
  have ht : ContinuousAt P.tunneling 0 := hd.inv₀ hne
  simpa using ht.tendsto

theorem thick_limit (h : P.E < P.Q.V₀) : Tendsto P.tunneling atTop (𝓝 0) := by
  have hp : 0 < P.tunnelFactor / 4 := div_pos (P.tunnelFactor_pos h) (by norm_num)
  have ht := (P.decay_limit h).div (P.scaledDenom_limit h) hp.ne'
  rw [zero_div] at ht
  exact ht.congr fun a => (P.scaled_formula a).symm

/-- The exact leading coefficient of T(a) as a tends to infinity. -/
theorem thick_asymptotic (h : P.E < P.Q.V₀) :
    Tendsto (fun a => Real.exp (2 * P.κ * a) * P.tunneling a) atTop
      (𝓝 (16 * P.E * (P.Q.V₀ - P.E) / P.Q.V₀ ^ 2)) := by
  have hp : 0 < P.tunnelFactor / 4 := div_pos (P.tunnelFactor_pos h) (by norm_num)
  have ht := (P.scaledDenom_limit h).inv₀ hp.ne'
  have he : (P.tunnelFactor / 4)⁻¹ = 16 * P.E * (P.Q.V₀ - P.E) / P.Q.V₀ ^ 2 := by
    rw [tunnelFactor]
    field_simp [P.energy_pos.ne', (P.energy_pos.trans h).ne', (sub_pos.mpr h).ne']
    ring
  rw [he] at ht
  refine ht.congr fun a => ?_
  rw [P.scaled_formula, ← mul_div_assoc, decay, Real.exp_neg,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_div]

/-- Increasing a sufficiently wide barrier by d multiplies the transmission
by a factor tending to exp(−2κd). -/
theorem thick_ratio (h : P.E < P.Q.V₀) (d : ℝ) :
    Tendsto (fun a => P.tunneling (a + d) / P.tunneling a) atTop
      (𝓝 (Real.exp (-(2 * P.κ * d)))) := by
  have hp : 0 < P.tunnelFactor / 4 := div_pos (P.tunnelFactor_pos h) (by norm_num)
  have ht := P.scaledDenom_limit h
  have hshift : Tendsto (fun a => P.scaledDenom (a + d)) atTop (𝓝 (P.tunnelFactor / 4)) :=
    ht.comp (tendsto_atTop_add_const_right _ d tendsto_id)
  have hr := (ht.div hshift hp.ne').const_mul (P.decay d)
  rw [div_self hp.ne', mul_one] at hr
  refine hr.congr fun a => ?_
  have ha : P.decay (a + d) = P.decay a * P.decay d := by
    unfold decay
    rw [← Real.exp_add]
    congr 1
    ring
  change P.decay d * (P.scaledDenom a / P.scaledDenom (a + d)) = _
  rw [P.scaled_formula, P.scaled_formula, ha]
  field_simp [(P.decay_pos a).ne', (P.scaledDenom_pos h a).ne',
    (P.scaledDenom_pos h (a + d)).ne']

end QM.Scattering.Problem
end
