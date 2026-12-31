module

public import QM.BoseHubbard.DimerEigen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Explicit two-particle propagator of the Bose–Hubbard dimer

The two even levels combine into a sinusoid. Their mean energy U/2
gives a global phase. The odd level contributes a relative phase.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

open Complex (I)

def angle (h : Hbar) (s t : ℝ) : ℝ := s * t / (2 * h.val)

def cosine (h : Hbar) (s t : ℝ) : ℂ := (Real.cos (angle h s t) : ℂ)
def sineI (h : Hbar) (s t : ℝ) : ℂ := I * (Real.sin (angle h s t) : ℂ)

theorem phase_half (h : Hbar) (s t : ℝ) :
    Spectral.phase h (s / 2) t = cosine h s t - sineI h s t := by
  have he : -I / (h.val : ℂ) * ((s / 2 : ℝ) : ℂ) * t =
      ((-angle h s t : ℝ) : ℂ) * I := by
    rw [angle]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [Spectral.phase, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, cosine, sineI]
  ring

theorem phase_level (h : Hbar) (U s t : ℝ) :
    Spectral.phase h (level U s) t =
      Spectral.phase h (U / 2) t * (cosine h s t - sineI h s t) := by
  rw [← phase_half, Spectral.phase, Spectral.phase, Spectral.phase, ← Complex.exp_add, level]
  congr 1
  push_cast
  ring

theorem phase_level_neg (h : Hbar) (U s t : ℝ) :
    Spectral.phase h (level U (-s)) t =
      Spectral.phase h (U / 2) t * (cosine h s t + sineI h s t) := by
  rw [phase_level]
  simp [cosine, sineI, angle, neg_div]

theorem phase_double (h : Hbar) (U t : ℝ) :
    Spectral.phase h U t = Spectral.phase h (U / 2) t * Spectral.phase h (U / 2) t := by
  rw [Spectral.phase, Spectral.phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def staySep (h : Hbar) (J U t : ℝ) : ℂ :=
  cosine h (gap J U) t + sineI h (gap J U) t * (U / (gap J U : ℂ))

def stayEven (h : Hbar) (J U t : ℝ) : ℂ :=
  cosine h (gap J U) t - sineI h (gap J U) t * (U / (gap J U : ℂ))

def mix (h : Hbar) (J U t : ℝ) : ℂ :=
  sineI h (gap J U) t * (4 * J / (gap J U : ℂ))

/-- Full two-particle propagator for arbitrary real J and U, including
zero hopping and zero interaction simultaneously. -/
theorem flow_state (h : Hbar) (J U t : ℝ) (x y z : ℂ) :
    flow h J U t (state x y z : Space Mode) = Spectral.phase h (U / 2) t •
      (state (staySep h J U t * x + mix h J U t * y)
        (mix h J U t * x + stayEven h J U t * y)
        (Spectral.phase h (U / 2) t * z) : Space Mode) := by
  rw [flow_spectral, phase_level, phase_level_neg, phase_double h U t]
  have hm : minus = state 0 0 1 := by simp [state]
  rw [hm]
  simp only [← Submodule.coe_smul, ← Submodule.coe_add]
  apply congrArg Subtype.val
  simp only [branch, state_smul, state_add, Complex.ofReal_neg, div_neg, staySep, mix, stayEven]
  congr 1 <;> ring

theorem flow_separated (h : Hbar) (J U t : ℝ) :
    flow h J U t (ket oneEach) = Spectral.phase h (U / 2) t •
      (state (staySep h J U t) (mix h J U t) 0 : Space Mode) := by
  rw [← separated_state, flow_state]
  simp

theorem flow_left (h : Hbar) (J U t : ℝ) :
    flow h J U t (ket bothLeft) = Spectral.phase h (U / 2) t •
      (state (mix h J U t * b) (stayEven h J U t * b)
        (Spectral.phase h (U / 2) t * b) : Space Mode) := by
  rw [← left_state, flow_state]
  simp

theorem flow_zero (h : Hbar) (t : ℝ) (v : Space Mode) (hv : v ∈ sector Mode 2) :
    flow h 0 0 t v = v := by
  rw [sector_state hv, flow_state]
  simp [mix, staySep, stayEven, cosine, sineI, angle, gap, Spectral.phase]

end Dimer

end QM.BoseHubbard
end
