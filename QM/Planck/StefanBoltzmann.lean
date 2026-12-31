module

public import QM.Planck.Integral
public import QM.Planck.Radiation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stefan–Boltzmann energy density and radiant exitance

Frequency integration gives the total energy per unit volume. Projecting
isotropic intensity over an outgoing hemisphere gives the power crossing a
unit surface. The two laws have different constants.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Real Set MeasureTheory

variable {h c k T : ℝ}

/-- Integrated thermal energy per unit volume of an isotropic blackbody field. -/
def totalDensity (h c k T : ℝ) : ℝ := ∫ ν in Ioi 0, radiationDensity h c k T ν

/-- The historical constant a in u = a T⁴, using ordinary Planck constant h. -/
def radiationConstant (h c k : ℝ) : ℝ := 8 * π ^ 5 * k ^ 4 / (15 * c ^ 3 * h ^ 3)

/-- The Stefan–Boltzmann constant for power per emitting area. -/
def stefanConstant (h c k : ℝ) : ℝ := 2 * π ^ 5 * k ^ 4 / (15 * c ^ 2 * h ^ 3)

theorem radiationConstant_pos (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) :
    0 < radiationConstant h c k := by unfold radiationConstant; positivity

theorem stefanConstant_pos (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) :
    0 < stefanConstant h c k := by unfold stefanConstant; positivity

/-- Planck's equations (286)–(288), with ζ(4) evaluated exactly. -/
theorem stefan_boltzmann_density (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    totalDensity h c k T = radiationConstant h c k * T ^ 4 := by
  have he : totalDensity h c k T =
      ∫ ν : ℝ in Ioi 0, 8 * π * h / c ^ 3 *
        (ν ^ 3 / (Real.exp (h / (k * T) * ν) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hν => radiationDensity_kernel hh hc hk hT hν
  rw [he, integral_const_mul, planck_integral (div_pos hh (mul_pos hk hT)), radiationConstant]
  field_simp

theorem radiationDensity_integrable (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    IntegrableOn (radiationDensity h c k T) (Ioi 0) := by
  by_contra hbad
  have he : totalDensity h c k T = 0 := integral_undef hbad
  rw [stefan_boltzmann_density hh hc hk hT] at he
  exact (mul_pos (radiationConstant_pos hh hc hk) (pow_pos hT 4)).ne' he

/-- Outward flux through a unit surface in an isotropic radiation field of density u.
The angular measure is normalized by 4π. The projection contributes cos θ. -/
def hemisphereFlux (c u : ℝ) : ℝ :=
  (c * u / (4 * π)) * ∫ _φ in (0 : ℝ)..2 * π,
    ∫ θ in (0 : ℝ)..π / 2, Real.sin θ * Real.cos θ

theorem hemisphereFlux_eq (c u : ℝ) : hemisphereFlux c u = c * u / 4 := by
  have h : ∫ θ in (0 : ℝ)..π / 2, Real.sin θ * Real.cos θ = 1 / 2 := by
    have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2)
      (f := Real.sin) (f' := Real.cos) (g := id)
      (fun x _ => Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn continuous_id
    rw [Real.sin_zero, Real.sin_pi_div_two] at hs
    simpa only [Function.comp_apply, id, integral_id, one_pow, zero_pow (by decide : 2 ≠ 0),
      sub_zero] using hs
  rw [hemisphereFlux, h, intervalIntegral.integral_const, smul_eq_mul]
  have := Real.pi_pos
  field_simp
  ring

/-- Stefan–Boltzmann law for power per area radiated into a hemisphere. -/
theorem stefan_boltzmann (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    hemisphereFlux c (totalDensity h c k T) = stefanConstant h c k * T ^ 4 := by
  rw [hemisphereFlux_eq, stefan_boltzmann_density hh hc hk hT, radiationConstant, stefanConstant]
  field_simp
  ring

/-- Equivalent coefficient written with ℏ instead of h. -/
theorem stefanConstant_hbar (hbar c k : ℝ) :
    stefanConstant (2 * π * hbar) c k = π ^ 2 * k ^ 4 / (60 * c ^ 2 * hbar ^ 3) := by
  rw [stefanConstant]
  have := Real.pi_pos
  field_simp
  ring

end QM.Planck
