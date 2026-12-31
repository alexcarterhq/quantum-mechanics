module

public import QM.Coherent.Moments
public import QM.Wave.Gaussian
public import QM.Wave.WeylFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase-space displacement of the oscillator vacuum

The symmetrically ordered Weyl displacement in the wave representation
has exactly the phase of the Fock-space coherent state.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open MeasureTheory
open Complex (I)

private theorem displacement_exponent (α : ℂ) (u : ℝ) :
    ((-intensity α / 2 : ℝ) : ℂ) + (-(u : ℂ) ^ 2 / 2) +
      (2 * (u : ℂ) * (α / (Real.sqrt 2 : ℂ)) - (α / (Real.sqrt 2 : ℂ)) ^ 2) =
    ((Real.sqrt 2 * α.im * (u - Real.sqrt 2 * α.re / 2) : ℝ) : ℂ) * I +
      (-((u - Real.sqrt 2 * α.re : ℝ) : ℂ) ^ 2 / 2) := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hd : α / (Real.sqrt 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * α := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    apply (div_eq_iff (by exact Complex.ofReal_ne_zero.mpr (by positivity))).mpr
    rw [show (Real.sqrt 2 : ℂ) / 2 * α * Real.sqrt 2 = (Real.sqrt 2 : ℂ) ^ 2 / 2 * α by ring, h]
    ring
  rw [hd, intensity, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq, Complex.add_re,
      Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
    ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

variable (Q : QM.Wave.Oscillator)

theorem positionWidth_eq : Q.positionWidth = width Q := by
  rw [QM.Wave.Oscillator.positionWidth, mul_comm, length_relation, width]
  ring

theorem momentumWidth_eq : Q.momentumWidth = momentumScale Q.hbar Q.mass Q.omega := by
  have h := Q.ground_uncertainty
  rw [Q.ground_position_sd, Q.ground_momentum_sd, positionWidth_eq] at h
  apply mul_left_cancel₀ (width_pos Q).ne'
  have h' := physical_scales Q.hbar Q.mass Q.omega Q.hbar_pos Q.mass_pos Q.omega_pos
  rw [h, width]
  linarith

def offset (α : ℂ) : ℝ := 2 * Q.positionWidth * α.re

def kick (α : ℂ) : ℝ := 2 * Q.momentumWidth * α.im

theorem offset_eq (α : ℂ) : offset Q α = Real.sqrt 2 * Q.reference.ξ * α.re := by
  rw [offset, positionWidth_eq, length_relation, width]

theorem offset_orbit (α : ℂ) (t : ℝ) : offset Q (phase Q.omega t * α) = center Q α t := by
  rw [center, meanX_eq, offset, positionWidth_eq, width]

theorem kick_orbit (α : ℂ) (t : ℝ) :
    kick Q (phase Q.omega t * α) = meanP (momentumScale Q.hbar Q.mass Q.omega) Q.omega α t := by
  rw [kick, meanP_eq, momentumWidth_eq]

private theorem shifted_ratio (α : ℂ) (x : ℝ) :
    (x - offset Q α) / Q.reference.ξ = x / Q.reference.ξ - Real.sqrt 2 * α.re := by
  have hx := Q.reference.ξ_ne_zero
  rw [offset_eq]
  field_simp

private theorem shifted_phase (α : ℂ) (x : ℝ) :
    kick Q α * (x - offset Q α / 2) / Q.hbar =
      Real.sqrt 2 * α.im * (x / Q.reference.ξ - Real.sqrt 2 * α.re / 2) := by
  have hx := Q.reference.ξ_ne_zero
  have hh := Q.hbar_pos.ne'
  rw [kick, QM.Wave.Oscillator.momentumWidth, offset_eq]
  field_simp

private theorem ground_form (x : ℝ) :
    Q.reference.eigenfunction 0 x = (1 / (Real.sqrt (Real.sqrt Real.pi * Q.reference.ξ) : ℂ)) *
      Complex.exp (-((x / Q.reference.ξ : ℝ) : ℂ) ^ 2 / 2) := by
  rw [Q.reference.eigenfunction_zero, Complex.ofReal_div, div_pow]
  dsimp only
  rw [
    show -(x : ℂ) ^ 2 / (2 * (Q.reference.ξ : ℂ) ^ 2) =
      -((x : ℂ) ^ 2 / (Q.reference.ξ : ℂ) ^ 2) / 2 by ring]

theorem gaussian_displacement (α : ℂ) (x : ℝ) :
    gaussian Q.reference α x =
      Q.toFreeParticle.centralPhase (kick Q α * (x - offset Q α / 2)) *
        Q.mode 0 (x - offset Q α) := by
  rw [gaussian, QM.Wave.FreeParticle.centralPhase, shifted_phase,
    QM.Wave.Oscillator.mode, ground_form, ground_form, shifted_ratio, Complex.ofReal_exp,
    mul_left_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
    displacement_exponent, Complex.exp_add]
  ring

theorem displaced_ground (α : ℂ) :
    inBasis Q.system.modes α =
      Q.toFreeParticle.displacement (offset Q α) (kick Q α) Q.ground := by
  apply Lp.ext
  refine (gaussian_ae Q α).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (Q.toFreeParticle.displacement_ae (offset Q α) (kick Q α) Q.ground).symm
  filter_upwards [QM.Wave.shift_ae (offset Q α) (Q.mode_ae 0)] with x hx
  rw [gaussian_displacement, QM.Wave.Oscillator.ground, hx]

/-- The global phase is fixed by the zero-point energy. -/
theorem displaced_orbit (α : ℂ) (t : ℝ) :
    wave Q α t = phase (Q.omega / 2) t •
      Q.toFreeParticle.displacement (center Q α t)
        (meanP (momentumScale Q.hbar Q.mass Q.omega) Q.omega α t) Q.ground := by
  rw [wave, orbitInBasis_eq, displaced_ground, offset_orbit, kick_orbit]

end QM.Coherent
end
