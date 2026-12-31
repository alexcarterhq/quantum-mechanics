module

public import QM.Planck.StefanBoltzmann
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wavelength and frequency measures for thermal radiation

The map from wavelength to ordinary frequency is the decreasing involution
λ ↦ c/λ. The absolute Jacobian changes the density and its peak position.
The integrals over any measurable wavelength band and its frequency image agree.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Real Set MeasureTheory

variable {h c k T l : ℝ}

/-- Wavelength spectral density, including the Jacobian in the definition. -/
def wavelengthDensity (h c k T l : ℝ) : ℝ :=
  |deriv (fun x => c / x) l| * radiationDensity h c k T (c / l)

/-- Wavelength radiance of a single polarization. -/
def wavelengthRadiance (h c k T l : ℝ) : ℝ :=
  c * wavelengthDensity h c k T l / (8 * π)

theorem frequency_deriv (c : ℝ) (hl : 0 < l) :
    HasDerivAt (fun x => c / x) (-(c / l ^ 2)) l := by
  refine ((hasDerivAt_const l c).div (hasDerivAt_id' l) hl.ne').congr_deriv ?_
  ring

theorem wavelengthDensity_eq (hc : 0 < c) (h k T : ℝ) (hl : 0 < l) :
    wavelengthDensity h c k T l = (c / l ^ 2) * radiationDensity h c k T (c / l) := by
  rw [wavelengthDensity, (frequency_deriv c hl).deriv, abs_neg, abs_of_pos (by positivity)]

theorem planck_wavelength (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hl : 0 < l) :
    wavelengthDensity h c k T l =
      8 * π * c * h / l ^ 5 / (Real.exp (c * h / (k * l * T)) - 1) := by
  rw [wavelengthDensity_eq hc h k T hl, planck_radiation hh hc hk hT (div_pos hc hl),
    show h * (c / l) / (k * T) = c * h / (k * l * T) by field_simp]
  field_simp

/-- The one-polarization form of Planck's equation (276). -/
theorem planck_wavelength_radiance (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hl : 0 < l) :
    wavelengthRadiance h c k T l =
      c ^ 2 * h / l ^ 5 / (Real.exp (c * h / (k * l * T)) - 1) := by
  rw [wavelengthRadiance, planck_wavelength hh hc hk hT hl]
  have := Real.pi_pos
  field_simp

private theorem frequency_involutive (hc : 0 < c) :
    Function.Involutive (fun x => c / x) := fun _ => div_div_cancel₀ hc.ne'

private theorem frequency_derivOn {s : Set ℝ} (hs : s ⊆ Ioi 0) (c : ℝ) :
    ∀ x ∈ s, HasDerivWithinAt (fun y => c / y) (deriv (fun y => c / y) x) s x := by
  intro x hx
  rw [(frequency_deriv c (hs hx)).deriv]
  exact (frequency_deriv c (hs hx)).hasDerivWithinAt

private theorem frequency_image (hc : 0 < c) : (fun x => c / x) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hc hx
  · exact fun hy => ⟨c / y, div_pos hc hy, div_div_cancel₀ hc.ne'⟩

/-- A measurable wavelength band carries the same energy as its image in frequency. -/
theorem wavelength_band (hc : 0 < c) (h k T : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hp : s ⊆ Ioi 0) :
    ∫ l in s, wavelengthDensity h c k T l =
      ∫ ν in (fun x => c / x) '' s, radiationDensity h c k T ν := by
  simpa only [wavelengthDensity, smul_eq_mul] using
    (integral_image_eq_integral_abs_deriv_smul hs (frequency_derivOn hp c)
      (frequency_involutive hc).injective.injOn (radiationDensity h c k T)).symm

theorem wavelengthDensity_integrable (hh : 0 < h) (hc : 0 < c) (hk : 0 < k)
    (hT : 0 < T) : IntegrableOn (wavelengthDensity h c k T) (Ioi 0) := by
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (frequency_derivOn (Set.Subset.refl (Ioi 0)) c)
    (frequency_involutive hc).injective.injOn (radiationDensity h c k T)
  rw [frequency_image hc] at he
  exact he.mp (radiationDensity_integrable hh hc hk hT)

theorem wavelength_total (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    ∫ l in Ioi 0, wavelengthDensity h c k T l = radiationConstant h c k * T ^ 4 := by
  rw [wavelength_band hc h k T measurableSet_Ioi (Set.Subset.refl _), frequency_image hc]
  exact stefan_boltzmann_density hh hc hk hT

end QM.Planck
