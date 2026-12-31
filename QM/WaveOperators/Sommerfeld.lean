module

public import QM.WaveOperators.FreeMultiplier
public import QM.Rutherford.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalization of Coulomb scattering phases

With kinetic coefficient `a=ℏ²/(2m)`, cyclic frequency `ξ` corresponds
to wave number `ρ=2π‖ξ‖`, energy `aρ²` and radialSpeed `2aρ/ℏ`. For `V=−k/r`
the signed Sommerfeld parameter is `η=−k/(2aρ)`. Evaluating the
stationary logarithm `log(2ρr)` on the free ray gives `log(4Et/ℏ)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Real
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

variable (A : HydrogenAtom 3)
local notation "P" => particle A

/-- The coefficient of minus the Laplacian in the atomic Hamiltonian. -/
abbrev kineticCoeff : ℝ := Coulomb.coefficient A.toSpaceDQuantumSystem

theorem kineticCoeff_pos : 0 < kineticCoeff A := Coulomb.coefficient_pos _

/-- Wave number in radians per unit length. -/
def waveNumber (ξ : Space 3) : ℝ := 2 * π * ‖ξ‖

theorem waveNumber_pos {ξ : Space 3} (hξ : ξ ≠ 0) : 0 < waveNumber ξ :=
  mul_pos (mul_pos zero_lt_two pi_pos) (norm_pos_iff.mpr hξ)

theorem waveNumber_continuous : Continuous waveNumber := by unfold waveNumber; fun_prop

/-- The charge product in the usual Sommerfeld parameter is `−A.k`. -/
def sommerfeld (ρ : ℝ) : ℝ := -A.k / (2 * kineticCoeff A * ρ)

theorem sommerfeld_eq (ρ : ℝ) :
    sommerfeld A ρ = -(A.m * A.k) / (ℏ.val ^ 2 * ρ) := by
  have hm : 0 < A.m := A.hm
  have hh := ℏ.2
  by_cases hρ : ρ = 0
  · simp [hρ, sommerfeld]
  rw [sommerfeld, kineticCoeff, Coulomb.coefficient]
  field_simp

theorem sommerfeld_measurable : Measurable (sommerfeld A) := by
  unfold sommerfeld
  fun_prop

theorem sommerfeld_continuousAt {ρ : ℝ} (hρ : 0 < ρ) : ContinuousAt (sommerfeld A) ρ :=
  continuousAt_const.div (continuousAt_const.mul (continuousAt_id' _))
    (mul_pos (mul_pos zero_lt_two (kineticCoeff_pos A)) hρ).ne'

def radialSpeed (ρ : ℝ) : ℝ := 2 * kineticCoeff A * ρ / ℏ.val

theorem radialSpeed_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < radialSpeed A ρ :=
  div_pos (mul_pos (mul_pos zero_lt_two (kineticCoeff_pos A)) hρ) ℏ.2

theorem energy_waveNumber (ξ : Space 3) :
    (P).energy ξ = kineticCoeff A * waveNumber ξ ^ 2 := by
  simp only [Particle.energy, Particle.scale, particle, Coulomb.comparison, kineticCoeff,
    Coulomb.coefficient, waveNumber, div_eq_mul_inv]
  ring

theorem velocity_waveNumber (ξ : Space 3) :
    ‖(P).velocity ξ‖ = radialSpeed A (waveNumber ξ) := by
  have hm : 0 < A.m := A.hm
  have hh := ℏ.2
  rw [Particle.velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (P).velocityScale_pos,
    Particle.velocityScale_eq]
  simp only [particle, Coulomb.comparison, radialSpeed, kineticCoeff, Coulomb.coefficient, waveNumber]
  field_simp

theorem symbol_waveNumber (ξ : Space 3) :
    symbol A ξ / ℏ.val = sommerfeld A (waveNumber ξ) := by
  have hh := ℏ.2
  rw [symbol_eq, velocity_waveNumber, radialSpeed, sommerfeld, inv_div]
  field_simp

theorem logarithm_scale (ξ : Space 3) :
    2 * waveNumber ξ * ‖(P).velocity ξ‖ = 4 * (P).energy ξ / ℏ.val := by
  rw [velocity_waveNumber, radialSpeed, energy_waveNumber]
  ring

theorem stationary_continuous (l : ℕ) : Continuous (fun η => Rutherford.partialS η l) := by
  have h {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
    apply Complex.continuousAt_Gamma
    rintro m rfl
    simp at hz
    exact (Nat.cast_nonneg m).not_gt hz
  apply continuous_iff_continuousAt.mpr
  intro η
  refine ContinuousAt.div ?_ ?_ (Complex.Gamma_ne_zero_of_re_pos (Rutherford.lower_re η l))
  · exact (h (Rutherford.upper_re η l)).comp (f := fun x : ℝ =>
      (l : ℂ) + 1 + Complex.I * (x : ℂ)) (by fun_prop)
  · exact (h (Rutherford.lower_re η l)).comp (f := fun x : ℝ =>
      (l : ℂ) + 1 - Complex.I * (x : ℂ)) (by fun_prop)

def numberOfEnergy (e : ℝ) : ℝ := Real.sqrt (e / kineticCoeff A)

theorem numberOfEnergy_eq (ξ : Space 3) : numberOfEnergy A ((P).energy ξ) = waveNumber ξ := by
  rw [numberOfEnergy, energy_waveNumber, mul_div_cancel_left₀ _ (kineticCoeff_pos A).ne',
    waveNumber, Real.sqrt_sq (mul_nonneg (mul_pos zero_lt_two pi_pos).le (norm_nonneg _))]

/-- The stationary Γ-ratio converted to the reference using `log(t)`.
Its identification with the time-dependent S-matrix is a separate question. -/
def partialPhase (l : ℕ) (e : ℝ) : ℂ :=
  let η := sommerfeld A (numberOfEnergy A e)
  Complex.exp (((-2 * η * Real.log (4 * e / ℏ.val) : ℝ) : ℂ) * Complex.I) *
    Rutherford.partialS η l

theorem partialPhase_norm (l : ℕ) (e : ℝ) : ‖partialPhase A l e‖ = 1 := by
  simp only [partialPhase, norm_mul, Complex.norm_exp_ofReal_mul_I, Rutherford.partialS_norm,
    one_mul]

theorem partialPhase_measurable (l : ℕ) : Measurable (partialPhase A l) := by
  have he : Measurable (numberOfEnergy A) := by unfold numberOfEnergy; fun_prop
  have hs := (sommerfeld_measurable A).comp he
  refine Measurable.mul ?_ ((stationary_continuous l).measurable.comp hs)
  change Measurable (fun e : ℝ =>
    Complex.exp (((-2 * (sommerfeld A ∘ numberOfEnergy A) e * Real.log (4 * e / ℏ.val) : ℝ) : ℂ)
      * Complex.I))
  fun_prop

def partialMultiplier (l : ℕ) : Channel.BorelMultiplier :=
  ⟨partialPhase A l, partialPhase_measurable A l, 1, fun e => (partialPhase_norm A l e).le⟩

end QM.WaveOperators.Dollard
