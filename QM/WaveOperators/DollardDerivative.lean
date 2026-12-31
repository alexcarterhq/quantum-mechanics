module

public import QM.WaveOperators.DollardMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiation of the prepared state

The phase derivative supplies a term proportional to `V(v)/t`.
The chirp derivative is a genuine Hilbert-space derivative on the
quadratic-moment domain, with norm bounded by `C(1+log² t)/t²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace FourierTransform SchwartzMap ContDiff

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A

/-- Signed coefficient in the comparison derivative. -/
def beta (d : Direction) : ℂ := (d.time 1 : ℂ) * (Complex.I / (ℏ.val : ℂ))

/-- Speed of the correcting chirp parameter. -/
def slope (t : ℝ) : ℝ := d.time 1 * (P).velocityScale⁻¹ / t ^ 2

theorem slope_abs (t : ℝ) :
    |slope A d t| = (P).velocityScale⁻¹ / t ^ 2 := by
  rw [slope, abs_div, abs_mul, abs_inv, Direction.abs_time, abs_one,
    abs_of_pos (P).velocityScale_pos, abs_of_nonneg (sq_nonneg t), one_mul]

theorem flight_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => -(P).flight (d.time s)) (slope A d t) t := by
  have h := (((d.derivative t).const_mul (P).velocityScale).inv
    (mul_ne_zero (P).velocityScale_pos.ne' (d.time_ne ht))).neg
  have he : -(-((P).velocityScale * d.time 1) / ((P).velocityScale * d.time t) ^ 2) =
      slope A d t := by
    have hd : d.time t ^ 2 = t ^ 2 := by cases d <;> simp [Direction.time]
    rw [mul_pow, hd, slope]
    have hs := (P).velocityScale_pos
    field_simp
  rw [he] at h
  exact h

private theorem inverse_derivative {v : ℝ → H} {w : H} {t : ℝ} (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => (F).symm (v s)) ((F).symm w) t := by
  let B := (F).symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := (hasDerivAt_const t B).clm_apply hv
  rw [zero_apply, zero_add] at hd
  exact hd

namespace Test

variable (u : Test)

theorem profile_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (profile A d u.vector)
      ((-beta d / (t : ℂ)) • multiplier (symbol A) ⟨_, u.mem_profile A d t⟩) t := by
  have hd := (Spectral.derivative (multiplier (symbol A))
    (multiplier_selfAdjoint (symbol_measurable A)) ℏ ⟨u.vector, u.mem_symbol A⟩
    (d.time (Real.log t))).scomp t
      ((d.derivative (Real.log t)).comp t (Real.hasDerivAt_log ht.ne'))
  rw [show -beta d / (t : ℂ) =
      ((d.time 1 * t⁻¹ : ℝ) : ℂ) * (-Complex.I / (ℏ.val : ℂ)) by
    unfold beta
    push_cast
    ring, mul_smul, Complex.coe_smul]
  exact hd

/-- Initial state after the logarithmic modifier and inverse chirp. -/
def prepared (t : ℝ) : H := prepare A d t (profile A d u.vector t)

/-- The part of the velocity not canceled by the Coulomb potential. -/
def residual (t : ℝ) : H :=
  (slope A d t : ℂ) • (chirp 3).U (-(P).flight (d.time t))
    (-Complex.I • multiplier phaseSymbol ⟨_, u.profile_domain A d t⟩)

theorem residual_bound (t : ℝ) :
    ‖u.residual A d t‖ ≤ ((P).velocityScale⁻¹ * u.momentBound A) *
      ((1 + Real.log t ^ 2) / t ^ 2) := by
  rw [residual, norm_smul, Dynamics.norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    slope_abs, norm_neg, Complex.norm_I, one_mul]
  have hs := (P).velocityScale_pos
  refine (mul_le_mul_of_nonneg_left (u.profile_bound A d t) (by positivity)).trans_eq ?_
  ring

theorem chirp_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (chirp 3).U (-(P).flight (d.time s)) ((F).symm
      (profile A d u.vector t))) (u.residual A d t) t := by
  have hd := Spectral.derivative (multiplier phaseSymbol)
    (multiplier_selfAdjoint (WaveOperators.symbol_measurable 3)) ⟨1, one_pos⟩
      ⟨_, u.profile_domain A d t⟩ (-(P).flight (d.time t))
  rw [Spectral.intertwines] at hd
  have hc := hd.scomp t (flight_derivative A d ht)
  simp only [Complex.ofReal_one, div_one] at hc
  rw [residual, map_smul, Complex.coe_smul]
  exact hc

theorem prepared_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => u.prepared A d s)
      ((-beta d / (t : ℂ)) • prepare A d t
        (multiplier (symbol A) ⟨_, u.mem_profile A d t⟩) + u.residual A d t) t := by
  have hi := inverse_derivative (u.profile_derivative A d ht)
  rw [map_smul] at hi
  have hd := (chirp 3).action_derivative (flight_derivative A d ht).continuousAt hi
    (u.chirp_derivative A d ht)
  rw [map_smul] at hd
  exact hd

end Test
end QM.WaveOperators.Dollard
