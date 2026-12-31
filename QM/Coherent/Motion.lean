module

public import QM.Coherent.Oscillator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coherent-state motion

In physical oscillator units, the two quadrature means obey Hamilton's
equations. The exact quantum motion also retains the ground-state phase.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp InnerProductSpace
open Complex (I)

theorem phase_parts (ω t : ℝ) :
    phase ω t = (Real.cos (ω * t) : ℂ) - Real.sin (ω * t) * I := by
  rw [phase, show (-I * (ω : ℂ)) * t = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  ring

theorem survival (ω : ℝ) (α : ℂ) (t : ℝ) :
    ‖⟪state α, orbit ω α t⟫_ℂ‖ ^ 2 =
      Real.exp (-4 * intensity α * Real.sin (ω * t / 2) ^ 2) := by
  rw [return_probability, show α - phase ω t * α = (1 - phase ω t) * α by ring,
    norm_mul, mul_pow, norm_sub_rev (1 : ℂ), phase,
    show (-I * (ω : ℂ)) * t = I * ((-(ω * t) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, neg_div, Real.sin_neg,
    intensity]
  congr 1
  ring

/-- One period returns the initial ray and reverses the sign of the ket. -/
theorem one_period (ω : ℝ) (α : ℂ) (t : ℝ) (ht : ω * t = 2 * Real.pi) :
    orbit ω α t = -state α := by
  have ht' : ω / 2 * t = Real.pi := by rw [div_mul_eq_mul_div, ht]; ring
  rw [orbit_eq, phase_parts, phase_parts, ht', ht]
  simp

theorem annihilation_orbit_mean (ω : ℝ) (α : ℂ) (t : ℝ) :
    ⟪orbit ω α t, annihilation (evolved ω α t)⟫_ℂ = phase ω t * α := by
  rw [annihilation_orbit, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_orbit]
  simp

def meanX (q ω : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  (⟪orbit ω α t, position q (evolved ω α t)⟫_ℂ).re

def meanP (p ω : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  (⟪orbit ω α t, momentum p (evolved ω α t)⟫_ℂ).re

theorem meanX_eq (q ω : ℝ) (α : ℂ) (t : ℝ) :
    meanX q ω α t = 2 * q * (phase ω t * α).re := by
  have h := position_mean q (evolved ω α t)
  change ⟪orbit ω α t, _⟫_ℂ =
    ((2 * q * (⟪orbit ω α t, annihilation (evolved ω α t)⟫_ℂ).re : ℝ) : ℂ) at h
  rw [meanX, h, Complex.ofReal_re, annihilation_orbit_mean]

theorem meanP_eq (p ω : ℝ) (α : ℂ) (t : ℝ) :
    meanP p ω α t = 2 * p * (phase ω t * α).im := by
  have h := momentum_mean p (evolved ω α t)
  change ⟪orbit ω α t, _⟫_ℂ =
    ((2 * p * (⟪orbit ω α t, annihilation (evolved ω α t)⟫_ℂ).im : ℝ) : ℂ) at h
  rw [meanP, h, Complex.ofReal_re, annihilation_orbit_mean]

theorem meanX_cos_sin (q ω : ℝ) (α : ℂ) (t : ℝ) :
    meanX q ω α t = 2 * q * (α.re * Real.cos (ω * t) + α.im * Real.sin (ω * t)) := by
  rw [meanX_eq, phase_parts]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem meanP_cos_sin (p ω : ℝ) (α : ℂ) (t : ℝ) :
    meanP p ω α t = 2 * p * (α.im * Real.cos (ω * t) - α.re * Real.sin (ω * t)) := by
  rw [meanP_eq, phase_parts]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Oscillator length scale in the convention X = q(a + a†). -/
def lengthScale (hbar m ω : ℝ) : ℝ := Real.sqrt (hbar / (2 * m * ω))

def momentumScale (hbar m ω : ℝ) : ℝ := m * ω * lengthScale hbar m ω

theorem physical_scales (hbar m ω : ℝ) (hh : 0 < hbar) (hm : 0 < m) (hw : 0 < ω) :
    2 * lengthScale hbar m ω * momentumScale hbar m ω = hbar := by
  rw [momentumScale, show 2 * lengthScale hbar m ω * (m * ω * lengthScale hbar m ω) =
    2 * m * ω * lengthScale hbar m ω ^ 2 by ring,
    lengthScale, Real.sq_sqrt (by positivity)]
  field_simp

/-- Ehrenfest's equations for the actual expectations in the evolving quantum state. -/
theorem ehrenfest (hbar m ω : ℝ) (hm : 0 < m) (α : ℂ) (t : ℝ) :
    HasDerivAt (meanX (lengthScale hbar m ω) ω α)
      (meanP (momentumScale hbar m ω) ω α t / m) t ∧
    HasDerivAt (meanP (momentumScale hbar m ω) ω α)
      (-(m * ω ^ 2) * meanX (lengthScale hbar m ω) ω α t) t := by
  have h := (phase_hasDerivAt ω t).mul_const α
  have hx := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul
    (2 * lengthScale hbar m ω)
  have hp := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul
    (2 * momentumScale hbar m ω)
  rw [show meanX (lengthScale hbar m ω) ω α =
      fun s => 2 * lengthScale hbar m ω * (phase ω s * α).re by funext s; exact meanX_eq _ _ _ _,
    show meanP (momentumScale hbar m ω) ω α =
      fun s => 2 * momentumScale hbar m ω * (phase ω s * α).im by funext s; exact meanP_eq _ _ _ _]
  constructor
  · refine hx.congr_deriv ?_
    simp [momentumScale]
    field_simp
  · refine hp.congr_deriv ?_
    simp [momentumScale]
    ring

theorem evolved_eq (ω : ℝ) (α : ℂ) (t : ℝ) :
    evolved ω α t = phase (ω / 2) t • vector (phase ω t * α) :=
  Subtype.ext (orbit_eq ω α t)

theorem meanX_deviation (q ω : ℝ) (α : ℂ) (t : ℝ) :
    ‖position q (evolved ω α t) - (meanX q ω α t : ℂ) • orbit ω α t‖ = |q| := by
  rw [evolved_eq, meanX_eq, orbit_eq, position, map_smul, map_smul, ← smul_add,
    smul_comm (q : ℂ), smul_comm ((2 * q * (phase ω t * α).re : ℝ) : ℂ),
    ← smul_sub, norm_smul, norm_phase, one_mul]
  exact position_deviation q _

theorem meanP_deviation (p ω : ℝ) (α : ℂ) (t : ℝ) :
    ‖momentum p (evolved ω α t) - (meanP p ω α t : ℂ) • orbit ω α t‖ = |p| := by
  rw [evolved_eq, meanP_eq, orbit_eq, momentum, map_smul, map_smul, ← smul_sub,
    smul_comm (I * (p : ℂ)), smul_comm ((2 * p * (phase ω t * α).im : ℝ) : ℂ),
    ← smul_sub, norm_smul, norm_phase, one_mul]
  exact momentum_deviation p _

/-- The wave packet keeps both of its quantum widths for all real times. -/
theorem minimum_uncertainty_orbit (hbar m ω : ℝ) (hh : 0 < hbar) (hm : 0 < m)
    (hw : 0 < ω) (α : ℂ) (t : ℝ) :
    let q := lengthScale hbar m ω
    let p := momentumScale hbar m ω
    ‖position q (evolved ω α t) - (meanX q ω α t : ℂ) • orbit ω α t‖ *
    ‖momentum p (evolved ω α t) - (meanP p ω α t : ℂ) • orbit ω α t‖ = hbar / 2 := by
  dsimp only
  rw [meanX_deviation, meanP_deviation]
  have h := minimum_uncertainty _ _ hbar hh (physical_scales hbar m ω hh hm hw) α
  rwa [position_deviation, momentum_deviation] at h

section Representation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (B : HilbertBasis ℕ ℂ H)

theorem state_series (α : ℂ) : HasSum (fun n => amplitude α n • B n) (inBasis B α) :=
  B.hasSum_repr_symm (state α)

def orbitInBasis (ω : ℝ) (α : ℂ) (t : ℝ) : H := B.repr.symm (orbit ω α t)

theorem orbitInBasis_eq (ω : ℝ) (α : ℂ) (t : ℝ) :
    orbitInBasis B ω α t = phase (ω / 2) t • inBasis B (phase ω t * α) := by
  rw [orbitInBasis, orbit_eq, map_smul, inBasis]

theorem orbitInBasis_coeff (ω : ℝ) (α : ℂ) (t : ℝ) (n : ℕ) :
    B.repr (orbitInBasis B ω α t) n = orbit ω α t n := by
  rw [orbitInBasis, LinearIsometryEquiv.apply_symm_apply]

theorem orbitInBasis_energy_domain (hbar ω : ℝ) (α : ℂ) (t : ℝ) :
    Summable (fun n => ‖(energy hbar ω n : ℂ) * B.repr (orbitInBasis B ω α t) n‖ ^ 2) := by
  simp_rw [orbitInBasis_coeff]
  exact orbit_mem_energy_domain hbar ω α t

theorem orbitInBasis_hasDerivAt (ω : ℝ) (α : ℂ) (t : ℝ) :
    HasDerivAt (orbitInBasis B ω α) (B.repr.symm (deriv (orbit ω α) t)) t := by
  let F := B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact F.hasFDerivAt.comp_hasDerivAt t (orbit_hasDerivAt ω α t).differentiableAt.hasDerivAt

theorem orbitInBasis_schrodinger (hbar ω : ℝ) (α : ℂ) (t : ℝ) :
    (I * hbar) • deriv (orbitInBasis B ω α) t =
      B.repr.symm (hamiltonian hbar ω (orbit ω α t) (orbit_mem_energy_domain hbar ω α t)) := by
  rw [(orbitInBasis_hasDerivAt B ω α t).deriv, ← map_smul, schrodinger]

end Representation

end QM.Coherent
end
