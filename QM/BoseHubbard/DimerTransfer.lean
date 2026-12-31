module

public import QM.BoseHubbard.DimerMeasurements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interacting pair transfer at commensurate dimer energies

With J = √3 ε and U = 4 ε for ε > 0, the levels are −2 ε, 4 ε
and 6 ε. A pair localized on one site evolves into a superposition
of the two doubly occupied configurations, transfers to the other
site and returns. No limit of small or large coupling is required.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

open Complex (I)

/-- One quarter of the period used below. -/
def τ (h : Hbar) (ε : ℝ) : ℝ := Real.pi * h.val / (4 * ε)

theorem τ_pos (h : Hbar) {ε : ℝ} (hε : 0 < ε) : 0 < τ h ε :=
  div_pos (mul_pos Real.pi_pos h.property) (by positivity)

theorem matched_gap {ε : ℝ} (hε : 0 < ε) :
    gap (Real.sqrt 3 * ε) (4 * ε) = 8 * ε := by
  have he : (4 * ε) ^ 2 + 16 * (Real.sqrt 3 * ε) ^ 2 = (8 * ε) ^ 2 := by
    rw [mul_pow (Real.sqrt 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [gap, he, Real.sqrt_sq (by positivity)]

theorem matched_angles (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    angle h (gap (Real.sqrt 3 * ε) (4 * ε)) (τ h ε) = Real.pi ∧
    angle h (4 * ε) (τ h ε) = Real.pi / 2 := by
  have hh := h.property
  rw [matched_gap hε, angle, angle, τ]
  constructor <;> field_simp
  norm_num

/-- Quarter-period action on all three components. -/
theorem quarter_period (h : Hbar) {ε : ℝ} (hε : 0 < ε) (x y z : ℂ) :
    flow h (Real.sqrt 3 * ε) (4 * ε) (τ h ε) (state x y z : Space Mode) =
      (state (I * x) (I * y) (-z) : Space Mode) := by
  obtain ⟨ha, hb⟩ := matched_angles h hε
  rw [flow_state, phase_half]
  simp only [staySep, stayEven, mix, cosine, sineI, ha, hb, Real.sin_pi,
    Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_neg, Complex.ofReal_one, ← Submodule.coe_smul, state_smul]
  apply congrArg Subtype.val
  congr 1
  · ring
  · ring
  · simp [← mul_assoc, Complex.I_mul_I]

/-- The two output amplitudes at the quarter period, with their relative phase. -/
theorem pair_superposition (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    flow h (Real.sqrt 3 * ε) (4 * ε) (τ h ε) (ket bothLeft) =
      ((I - 1) / 2) • ket bothLeft + ((I + 1) / 2) • ket bothRight := by
  rw [← left_state, quarter_period h hε, expanded, left_state]
  have hl : b * (I * b + -b) = (I - 1) / 2 := by
    rw [show b * (I * b + -b) = (I - 1) * (b * b) by ring, b_sq]
    ring
  have hr : b * (I * b - -b) = (I + 1) / 2 := by
    rw [show b * (I * b - -b) = (I + 1) * (b * b) by ring, b_sq]
    ring
  rw [hl, hr, mul_zero, zero_smul, zero_add]

theorem pair_superposition_statistics (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    let v := flow h (Real.sqrt 3 * ε) (4 * ε) (τ h ε) (ket bothLeft)
    Projective.weight (modeEvent 0 1) v = 0 ∧
    Projective.weight (modeEvent 0 2) v = 1 / 2 ∧
    Projective.weight (modeEvent 0 0) v = 1 / 2 := by
  dsimp only
  rw [← left_state, quarter_period h hε, single_weight, left_weight, right_weight,
    show I * b + -b = (I - 1) * b by ring, show I * b - -b = (I + 1) * b by ring]
  simp only [norm_mul, mul_pow, b_norm_sq]
  norm_num [Complex.sq_norm, Complex.normSq_apply]

theorem flow_add (h : Hbar) (J U t s : ℝ) (v : Space Mode) :
    flow h J U (t + s) v = flow h J U t (flow h J U s v) := by
  rw [flow, BoseHubbard.evolve, Spectral.evolve_add]
  rfl

theorem half_period (h : Hbar) {ε : ℝ} (hε : 0 < ε) (x y z : ℂ) :
    flow h (Real.sqrt 3 * ε) (4 * ε) (2 * τ h ε) (state x y z : Space Mode) =
      (state (-x) (-y) z : Space Mode) := by
  rw [two_mul, flow_add, quarter_period h hε, quarter_period h hε,
    ← mul_assoc, Complex.I_mul_I, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul, neg_one_mul, neg_neg]

/-- Perfect transfer with a minus sign, despite nonzero interaction. -/
theorem pair_transfer (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    flow h (Real.sqrt 3 * ε) (4 * ε) (2 * τ h ε) (ket bothLeft) = -ket bothRight := by
  rw [← left_state, ← right_state, half_period h hε, ← neg_one_smul ℂ (state 0 b (-b) : Space Mode),
    ← Submodule.coe_smul, state_smul, neg_one_mul, neg_one_mul, neg_one_mul, neg_neg]

/-- Every state in the sector revives, including arbitrary superpositions. -/
theorem revival (h : Hbar) {ε : ℝ} (hε : 0 < ε) {v : Space Mode} (hv : v ∈ sector Mode 2) :
    flow h (Real.sqrt 3 * ε) (4 * ε) (4 * τ h ε) v = v := by
  rw [sector_state hv, show 4 * τ h ε = 2 * τ h ε + 2 * τ h ε by ring,
    flow_add, half_period h hε, half_period h hε, neg_neg, neg_neg]

end Dimer

end QM.BoseHubbard
end
