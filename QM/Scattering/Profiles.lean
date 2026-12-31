module

public import PhyslibAlpha.QuantumMechanics.RectangularBarrier.ProbabilityCurrent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real fundamental solutions for a rectangular barrier

The signed parameter q = 2m(V₀−E)/ℏ² is positive for tunneling, zero at
threshold, and negative when the interior wave propagates. The common
first-order system C' = qS, S' = C handles all three cases without
continuing a square root across zero.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering

open QuantumMechanics Set

/-- A barrier with positive incident energy and a symbolic positive value of ℏ. -/
structure Problem where
  Q : RectangularBarrier
  E : ℝ
  hbar : ℝ
  energy_pos : 0 < E
  hbar_pos : 0 < hbar

/-- A normalized real fundamental pair for the constant-coefficient interior equation. -/
structure Modes (q : ℝ) where
  C : ℝ → ℝ
  S : ℝ → ℝ
  C_zero : C 0 = 1
  S_zero : S 0 = 0
  dC : ∀ t, HasDerivAt C (q * S t) t
  dS : ∀ t, HasDerivAt S (C t) t

namespace Modes

variable {q : ℝ} (F : Modes q)

/-- The Wronskian equals its value at zero for all three energy regimes. -/
theorem invariant (t : ℝ) : F.C t ^ 2 - q * F.S t ^ 2 = 1 := by
  let W := fun x => F.C x * F.C x - q * (F.S x * F.S x)
  have h (x : ℝ) : HasDerivAt W 0 x := by
    have hd := ((F.dC x).mul (F.dC x)).sub (((F.dS x).mul (F.dS x)).const_mul q)
    exact hd.congr_deriv (by ring)
  have he : W t = W 0 := is_const_of_deriv_eq_zero
    (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0
  simpa [W, sq, F.C_zero, F.S_zero] using he

/-- For q=κ²>0 the two modes are cosh(κt) and sinh(κt)/κ. -/
def evanescent (κ : ℝ) (hκ : 0 < κ) (he : κ ^ 2 = q) : Modes q where
  C t := Real.cosh (κ * t)
  S t := Real.sinh (κ * t) / κ
  C_zero := by simp
  S_zero := by simp
  dC t := by
    have hd := (Real.hasDerivAt_cosh (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)
    refine hd.congr_deriv ?_
    rw [← he]
    field_simp [hκ.ne']
  dS t := by
    have hd := ((Real.hasDerivAt_sinh (κ * t)).comp t
      ((hasDerivAt_id t).const_mul κ)).div_const κ
    exact hd.congr_deriv (by field_simp [hκ.ne'])

/-- For q=0 both affine solutions survive. -/
def threshold (he : q = 0) : Modes q where
  C _ := 1
  S t := t
  C_zero := rfl
  S_zero := rfl
  dC t := by simpa [he] using hasDerivAt_const t (1 : ℝ)
  dS t := hasDerivAt_id t

/-- For q=−p²<0 the two modes are cos(pt) and sin(pt)/p. -/
def propagating (p : ℝ) (hp : 0 < p) (he : -(p ^ 2) = q) : Modes q where
  C t := Real.cos (p * t)
  S t := Real.sin (p * t) / p
  C_zero := by simp
  S_zero := by simp
  dC t := by
    have hd := (Real.hasDerivAt_cos (p * t)).comp t ((hasDerivAt_id t).const_mul p)
    refine hd.congr_deriv ?_
    rw [← he]
    field_simp [hp.ne']
  dS t := by
    have hd := ((Real.hasDerivAt_sin (p * t)).comp t
      ((hasDerivAt_id t).const_mul p)).div_const p
    exact hd.congr_deriv (by field_simp [hp.ne'])

end Modes

namespace Problem

variable (P : Problem)

/-- The same wave number occurs on both exterior half-lines. -/
def k : ℝ := Real.sqrt (2 * P.Q.m * P.E) / P.hbar

def q : ℝ := 2 * P.Q.m * (P.Q.V₀ - P.E) / P.hbar ^ 2

def width : ℝ := P.Q.upper - P.Q.lower

theorem width_pos : 0 < P.width := sub_pos.mpr P.Q.h_bounds

theorem k_pos : 0 < P.k :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two P.Q.hm) P.energy_pos)) P.hbar_pos

theorem k_sq : P.k ^ 2 = 2 * P.Q.m * P.E / P.hbar ^ 2 := by
  rw [k, div_pow, Real.sq_sqrt (mul_pos (mul_pos zero_lt_two P.Q.hm) P.energy_pos).le]

/-- The reflection amplitude depends on the contrast between the two regions. -/
def contrast : ℝ := (P.q + P.k ^ 2) / (2 * P.k)

theorem q_eq : P.q = 2 * P.k * P.contrast - P.k ^ 2 := by
  rw [contrast, mul_div_cancel₀ _ (mul_pos zero_lt_two P.k_pos).ne', add_sub_cancel_right]

theorem contrast_eq : P.contrast = P.Q.m * P.Q.V₀ / (P.hbar ^ 2 * P.k) := by
  rw [contrast, k_sq, q]
  field_simp [P.hbar_pos.ne', P.k_pos.ne']
  ring

theorem contrast_sq : P.contrast ^ 2 = P.Q.m * P.Q.V₀ ^ 2 / (2 * P.hbar ^ 2 * P.E) := by
  rw [contrast_eq, div_pow, mul_pow, mul_pow, k_sq]
  field_simp [P.hbar_pos.ne', P.Q.m_ne_zero, P.energy_pos.ne']

/-- Decay constant for E<V₀. Only the sub-barrier branch uses this expression. -/
def κ : ℝ := Real.sqrt (2 * P.Q.m * (P.Q.V₀ - P.E)) / P.hbar

theorem κ_pos (h : P.E < P.Q.V₀) : 0 < P.κ :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two P.Q.hm) (sub_pos.mpr h))) P.hbar_pos

theorem κ_sq (h : P.E < P.Q.V₀) : P.κ ^ 2 = P.q := by
  rw [κ, div_pow, Real.sq_sqrt (mul_pos (mul_pos zero_lt_two P.Q.hm) (sub_pos.mpr h)).le, q]

/-- Interior wave number for E>V₀. -/
def p : ℝ := Real.sqrt (2 * P.Q.m * (P.E - P.Q.V₀)) / P.hbar

theorem p_pos (h : P.Q.V₀ < P.E) : 0 < P.p :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two P.Q.hm) (sub_pos.mpr h))) P.hbar_pos

theorem p_sq (h : P.Q.V₀ < P.E) :
    P.p ^ 2 = 2 * P.Q.m * (P.E - P.Q.V₀) / P.hbar ^ 2 := by
  rw [p, div_pow, Real.sq_sqrt (mul_pos (mul_pos zero_lt_two P.Q.hm) (sub_pos.mpr h)).le]

def below (h : P.E < P.Q.V₀) : Modes P.q :=
  Modes.evanescent P.κ (P.κ_pos h) (P.κ_sq h)

def atThreshold (h : P.E = P.Q.V₀) : Modes P.q :=
  Modes.threshold (by simp [q, h])

def above (h : P.Q.V₀ < P.E) : Modes P.q :=
  Modes.propagating P.p (P.p_pos h) (by rw [P.p_sq h, q]; ring)

/-- Concrete fundamental pair for every positive incident energy. -/
def modes : Modes P.q :=
  if h : P.E < P.Q.V₀ then P.below h
  else if he : P.E = P.Q.V₀ then P.atThreshold he
  else P.above (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he))

theorem modes_below (h : P.E < P.Q.V₀) : P.modes = P.below h := by
  rw [modes, dite_eq_left h]

theorem modes_threshold (h : P.E = P.Q.V₀) : P.modes = P.atThreshold h := by
  rw [modes, dite_eq_right (not_lt.mpr h.ge), dite_eq_left h]

theorem modes_above (h : P.Q.V₀ < P.E) : P.modes = P.above h := by
  rw [modes, dite_eq_right h.not_gt, dite_eq_right h.ne']

end Problem
end QM.Scattering
end
