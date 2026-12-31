module

public import QM.Scattering.Profiles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solving both matching conditions

Choose unit outgoing amplitude at the right edge. Propagating the value 1
and derivative ik back through the interior determines the incoming and
reflected amplitudes at the left edge. All phases are relative to their
respective faces of the barrier.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering

open QuantumMechanics.RectangularBarrier

/-- Plane wave measured relative to a chosen interface. -/
def ray (k c x : ℝ) : ℂ := planeWave k (x - c)

@[simp] theorem ray_same (k c : ℝ) : ray k c c = 1 := by
  simp [ray, planeWave]

@[simp] theorem norm_ray (k c x : ℝ) : ‖ray k c x‖ = 1 := by
  rw [ray, planeWave, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem ray_eq (k c x : ℝ) : ray k c x = ray k c 0 * planeWave k x := by
  unfold ray planeWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasDerivAt_ray (k c x : ℝ) :
    HasDerivAt (ray k c) ((k : ℂ) * Complex.I * ray k c x) x := by
  have hd := (((((hasDerivAt_id x).sub_const c).ofReal_comp).const_mul
    (k : ℂ)).mul_const Complex.I).cexp
  refine hd.congr_deriv ?_
  simp [ray, planeWave]
  ring

namespace Problem

variable (P : Problem)

/-- Normalization by the transmitted amplitude avoids a singular linear solve. -/
def incident : ℂ :=
  (P.modes.C P.width : ℂ) +
    Complex.I * (((P.contrast - P.k) * P.modes.S P.width : ℝ) : ℂ)

def reflected : ℂ := -Complex.I * ((P.contrast * P.modes.S P.width : ℝ) : ℂ)

/-- No incident component from the right. -/
def right (x : ℝ) : ℂ := ray P.k P.Q.upper x

def rightSlope (x : ℝ) : ℂ := (P.k : ℂ) * Complex.I * P.right x

/-- Interior coordinate is the distance to the right edge. -/
def middle (x : ℝ) : ℂ :=
  (P.modes.C (P.Q.upper - x) : ℂ) -
    (P.k : ℂ) * Complex.I * (P.modes.S (P.Q.upper - x) : ℂ)

def middleSlope (x : ℝ) : ℂ :=
  -(P.q : ℂ) * (P.modes.S (P.Q.upper - x) : ℂ) +
    (P.k : ℂ) * Complex.I * (P.modes.C (P.Q.upper - x) : ℂ)

def left (x : ℝ) : ℂ :=
  P.incident * ray P.k P.Q.lower x + P.reflected * ray (-P.k) P.Q.lower x

def leftSlope (x : ℝ) : ℂ :=
  (P.k : ℂ) * Complex.I *
    (P.incident * ray P.k P.Q.lower x - P.reflected * ray (-P.k) P.Q.lower x)

theorem match_upper : P.middle P.Q.upper = P.right P.Q.upper := by
  simp [middle, right, P.modes.C_zero, P.modes.S_zero]

theorem match_upper_slope : P.middleSlope P.Q.upper = P.rightSlope P.Q.upper := by
  simp [middleSlope, rightSlope, right, P.modes.C_zero, P.modes.S_zero]

theorem match_lower : P.left P.Q.lower = P.middle P.Q.lower := by
  simp [left, middle, incident, reflected, width]
  ring

private theorem slope_algebra (q k g C S : ℝ) (hq : q = 2 * k * g - k ^ 2) :
    (k : ℂ) * Complex.I *
      ((C + Complex.I * (((g - k) * S : ℝ) : ℂ)) - -Complex.I * ((g * S : ℝ) : ℂ)) =
    -(q : ℂ) * S + (k : ℂ) * Complex.I * C := by
  rw [hq]
  apply Complex.ext <;> simp [sq]
  ring

theorem match_lower_slope : P.leftSlope P.Q.lower = P.middleSlope P.Q.lower := by
  simp only [leftSlope, ray_same, mul_one]
  exact slope_algebra P.q P.k P.contrast (P.modes.C P.width) (P.modes.S P.width) P.q_eq

/-- The left matching equations uniquely determine the two exterior amplitudes
once the outgoing wave and hence the interior profile have been fixed. -/
theorem amplitudes_unique (A B : ℂ) (h₀ : A + B = P.middle P.Q.lower)
    (h₁ : (P.k : ℂ) * Complex.I * (A - B) = P.middleSlope P.Q.lower) :
    A = P.incident ∧ B = P.reflected := by
  rw [← P.match_lower, left, ray_same, ray_same, mul_one, mul_one] at h₀
  rw [← P.match_lower_slope, leftSlope, ray_same, ray_same, mul_one, mul_one] at h₁
  have hd := mul_left_cancel₀
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr P.k_pos.ne') Complex.I_ne_zero) h₁
  constructor
  · linear_combination (h₀ + hd) / 2
  · linear_combination (h₀ - hd) / 2

/-! ## The stationary equation in each open region -/

theorem hasDerivAt_left (x : ℝ) : HasDerivAt P.left (P.leftSlope x) x := by
  have hd := ((hasDerivAt_ray P.k P.Q.lower x).const_mul P.incident).add
    ((hasDerivAt_ray (-P.k) P.Q.lower x).const_mul P.reflected)
  refine hd.congr_deriv ?_
  rw [leftSlope, Complex.ofReal_neg]
  ring

theorem hasDerivAt_right (x : ℝ) : HasDerivAt P.right (P.rightSlope x) x :=
  hasDerivAt_ray P.k P.Q.upper x

theorem hasDerivAt_middle (x : ℝ) : HasDerivAt P.middle (P.middleSlope x) x := by
  have hi := (hasDerivAt_id x).const_sub P.Q.upper
  have hC := ((P.modes.dC (P.Q.upper - x)).comp x hi).ofReal_comp
  have hS := ((P.modes.dS (P.Q.upper - x)).comp x hi).ofReal_comp
  refine (hC.sub (hS.const_mul ((P.k : ℂ) * Complex.I))).congr_deriv ?_
  simp [middleSlope]

theorem left_equation (x : ℝ) : HasDerivAt P.leftSlope (-(P.k ^ 2) • P.left x) x := by
  have hd := ((hasDerivAt_ray P.k P.Q.lower x).const_mul P.incident).sub
    ((hasDerivAt_ray (-P.k) P.Q.lower x).const_mul P.reflected)
  refine (hd.const_mul ((P.k : ℂ) * Complex.I)).congr_deriv ?_
  rw [left, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_neg, Complex.ofReal_pow]
  apply Complex.ext <;> simp [sq] <;> ring

theorem right_equation (x : ℝ) : HasDerivAt P.rightSlope (-(P.k ^ 2) • P.right x) x := by
  refine ((P.hasDerivAt_right x).const_mul ((P.k : ℂ) * Complex.I)).congr_deriv ?_
  rw [rightSlope, ← mul_assoc, ← sq, mul_pow, Complex.I_sq, Complex.real_smul]
  simp

theorem middle_equation (x : ℝ) : HasDerivAt P.middleSlope (P.q • P.middle x) x := by
  have hi := (hasDerivAt_id x).const_sub P.Q.upper
  have hC := ((P.modes.dC (P.Q.upper - x)).comp x hi).ofReal_comp
  have hS := ((P.modes.dS (P.Q.upper - x)).comp x hi).ofReal_comp
  refine ((hS.const_mul (-(P.q : ℂ))).add
    (hC.const_mul ((P.k : ℂ) * Complex.I))).congr_deriv ?_
  simp [middle, Complex.real_smul]
  ring

end Problem
end QM.Scattering
end
