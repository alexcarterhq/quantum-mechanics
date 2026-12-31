module

public import QM.Planck.Peaks
public import QM.Planck.Wavelength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wien displacement laws

The frequency maximum scales as T and is determined by the n = 3
root. The wavelength maximum scales as 1/T and uses the n = 5 root.
The two maximum locations are distinct even after unit conversion.
-/

@[expose] public section
noncomputable section

namespace QM.Planck

open Real

variable {h c k T ν l : ℝ}

def frequencyPeak (h k T : ℝ) : ℝ :=
  k * T / h * wienRoot 3 (by decide)

def wavelengthPeak (h c k T : ℝ) : ℝ :=
  c * h / (k * T * wienRoot 5 (by decide))

theorem frequencyPeak_pos (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    0 < frequencyPeak h k T :=
  mul_pos (div_pos (mul_pos hk hT) hh) (wienRoot_pos _)

theorem wavelengthPeak_pos (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    0 < wavelengthPeak h c k T :=
  div_pos (mul_pos hc hh) (mul_pos (mul_pos hk hT) (wienRoot_pos _))

theorem frequency_displacement (h k : ℝ) (hT : 0 < T) :
    frequencyPeak h k T / T = k / h * wienRoot 3 (by decide) := by
  rw [frequencyPeak, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

theorem wavelength_displacement (h c k : ℝ) (hT : 0 < T) :
    wavelengthPeak h c k T * T = c * h / (k * wienRoot 5 (by decide)) := by
  rw [wavelengthPeak, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  field_simp

theorem frequency_shape (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) (hν : 0 < ν) :
    radiationDensity h c k T ν =
      (8 * π * h / c ^ 3 * (k * T / h) ^ 3) * spectralShape 3 (h * ν / (k * T)) := by
  rw [planck_radiation hh hc hk hT hν, spectralShape]
  field_simp

theorem wavelength_shape (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) (hl : 0 < l) :
    wavelengthDensity h c k T l =
      (8 * π * c * h * (k * T / (c * h)) ^ 5) * spectralShape 5 (c * h / (k * l * T)) := by
  rw [planck_wavelength hh hc hk hT hl, spectralShape]
  field_simp

theorem frequency_argument (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) (ν : ℝ) :
    h * ν / (k * T) = wienRoot 3 (by decide) ↔ ν = frequencyPeak h k T := by
  rw [frequencyPeak]
  have he : k * T / h * wienRoot 3 (by decide) =
      (wienRoot 3 (by decide) * (k * T)) / h := by ring
  rw [he, div_eq_iff (mul_pos hk hT).ne', eq_div_iff hh.ne', mul_comm h]

theorem wavelength_argument (hk : 0 < k) (hT : 0 < T) (h c : ℝ) (hl : 0 < l) :
    c * h / (k * l * T) = wienRoot 5 (by decide) ↔ l = wavelengthPeak h c k T := by
  have hw := wienRoot_pos (by decide : 1 < 5)
  rw [wavelengthPeak, div_eq_iff (mul_pos (mul_pos hk hl) hT).ne',
    eq_div_iff (mul_pos (mul_pos hk hT) hw).ne',
    show wienRoot 5 (by decide) * (k * l * T) = l * (k * T * wienRoot 5 (by decide)) by ring]
  exact eq_comm

/-- A strict global maximum among all positive ordinary frequencies. -/
theorem frequency_peak (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hν : 0 < ν) (hne : ν ≠ frequencyPeak h k T) :
    radiationDensity h c k T ν < radiationDensity h c k T (frequencyPeak h k T) := by
  rw [frequency_shape hh hc hk hT hν,
    frequency_shape hh hc hk hT (frequencyPeak_pos hh hk hT),
    (frequency_argument hh hk hT _).mpr rfl]
  exact mul_lt_mul_of_pos_left
    (spectralShape_peak _ (div_pos (mul_pos hh hν) (mul_pos hk hT))
      (mt (frequency_argument hh hk hT ν).mp hne)) (by positivity)

/-- A strict global maximum among all positive wavelengths. -/
theorem wavelength_peak (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hl : 0 < l) (hne : l ≠ wavelengthPeak h c k T) :
    wavelengthDensity h c k T l < wavelengthDensity h c k T (wavelengthPeak h c k T) := by
  have hp := wavelengthPeak_pos hh hc hk hT
  rw [wavelength_shape hh hc hk hT hl, wavelength_shape hh hc hk hT hp,
    (wavelength_argument hk hT h c hp).mpr rfl]
  exact mul_lt_mul_of_pos_left
    (spectralShape_peak _ (div_pos (mul_pos hc hh) (mul_pos (mul_pos hk hl) hT))
      (mt (wavelength_argument hk hT h c hl).mp hne)) (by positivity)

theorem peak_product (hh : 0 < h) (c : ℝ) (hk : 0 < k) (hT : 0 < T) :
    frequencyPeak h k T * wavelengthPeak h c k T =
      c * (wienRoot 3 (by decide) / wienRoot 5 (by decide)) := by
  rw [frequencyPeak, wavelengthPeak]
  have := wienRoot_pos (by decide : 1 < 5)
  field_simp

/-- Converting the peak wavelength to frequency gives a strictly higher
frequency than the maximizer of energy density per unit frequency. -/
theorem peaks_distinct (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) :
    frequencyPeak h k T < c / wavelengthPeak h c k T := by
  rw [lt_div_iff₀ (wavelengthPeak_pos hh hc hk hT), peak_product hh c hk hT]
  refine mul_lt_of_lt_one_right hc ((div_lt_one (wienRoot_pos _)).mpr ?_)
  exact lt_trans (wienRoot_bounds (by decide : 1 < 3)).2
    (lt_trans (by norm_num : ((3 : ℕ) : ℝ) < ((5 : ℕ) : ℝ) - 1)
      (wienRoot_bounds (by decide : 1 < 5)).1)

end QM.Planck
