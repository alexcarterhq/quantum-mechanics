/-
Free motion and momentum measurements in one spatial dimension.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Free motion in the Fourier representation

The frequency variable `k` counts cycles per unit length, as in mathlib's Fourier
transform. Thus the physical momentum is `2π ℏ k`. The Born rule assigns density
`‖ψ(k)‖²` to a normalized frequency amplitude. A momentum event is its pullback
along the momentum function, so no second Jacobian is needed.

The mass and reduced Planck constant are arbitrary positive real numbers.
The final prediction computes an interval probability for a square-integrable
state with a finite frequency band. All times are real.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace QM.Wave

/-- The one-particle state space in one dimension, with Lebesgue measure. -/
abbrev Hilbert := Lp ℂ 2 (volume : Measure ℝ)

/-- Parameters of a nonrelativistic particle in a fixed system of units. -/
structure FreeParticle where
  /-- Particle mass. -/
  mass : ℝ
  /-- Reduced Planck constant. -/
  hbar : ℝ
  mass_pos : 0 < mass
  hbar_pos : 0 < hbar

/-- The Born measure of an amplitude in the coordinate in which it is written.
Its mass is one when the state is normalized. -/
def born (ψ : ℝ → ℂ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2))

/-- Replacing a representative by an almost-everywhere equal function leaves
the measure unchanged. -/
theorem born_congr {ψ φ : ℝ → ℂ} (h : ψ =ᵐ[volume] φ) : born ψ = born φ := by
  apply withDensity_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

/-- On a measurable event the real-valued mass is the integral of the density. -/
theorem born_real {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (born ψ).real s = ∫ x in s, ‖ψ x‖ ^ 2 := by
  rw [Measure.real, born, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg ‖ψ x‖)
    ((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ).integrableOn.1).symm

/-- The total Born mass of an L² vector is its squared Hilbert norm. -/
theorem born_mass (ψ : Hilbert) : (born ψ).real univ = ‖ψ‖ ^ 2 := by
  rw [born_real (Lp.memLp ψ) MeasurableSet.univ, setIntegral_univ]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) ψ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)]
  simp_rw [inner_self_eq_norm_sq]

/-- The Born measure of a unit vector is a probability measure. -/
theorem born_probability {ψ : Hilbert} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (born ψ) := by
  rw [isProbabilityMeasure_iff_real, born_mass, hψ, one_pow]

/-- A real, flat frequency amplitude on `[0,K]`. Normalization requires `K > 0`. -/
def band (K : ℝ) : ℝ → ℂ :=
  (Icc 0 K).indicator (fun _ => ((Real.sqrt K : ℂ)⁻¹))

theorem band_memLp (K : ℝ) : MemLp (band K) 2 volume := by
  refine memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _ (Or.inr ?_)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem band_density {K : ℝ} (hK : 0 < K) (k : ℝ) :
    ‖band K k‖ ^ 2 = (Icc 0 K).indicator (fun _ => K⁻¹) k := by
  by_cases hk : k ∈ Icc 0 K
  · rw [band, indicator_of_mem hk, indicator_of_mem hk, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg K), inv_pow, Real.sq_sqrt hK.le]
  · simp [band, hk]

/-- The mass of any event is the fraction of the band that it covers. -/
theorem band_mass {K : ℝ} (hK : 0 < K) {s : Set ℝ} (hs : MeasurableSet s) :
    (born (band K)).real s = volume.real (s ∩ Icc 0 K) / K := by
  rw [born_real (band_memLp K) hs]
  simp_rw [band_density hK]
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, div_eq_mul_inv]

/-- This is an honest normalized packet for every positive bandwidth. -/
theorem band_probability {K : ℝ} (hK : 0 < K) :
    IsProbabilityMeasure (born (band K)) := by
  rw [isProbabilityMeasure_iff_real, band_mass hK MeasurableSet.univ, univ_inter,
    Real.volume_real_Icc_of_le hK.le, sub_zero, div_self hK.ne']

namespace FreeParticle

variable (P : FreeParticle)

/-- Physical momentum at spatial frequency `k`. -/
def momentum (k : ℝ) : ℝ := 2 * Real.pi * P.hbar * k

/-- Free-particle kinetic energy, expressed in terms of spatial frequency. -/
def energy (k : ℝ) : ℝ := P.momentum k ^ 2 / (2 * P.mass)

theorem energy_nonneg (k : ℝ) : 0 ≤ P.energy k :=
  div_nonneg (sq_nonneg _) (mul_pos zero_lt_two P.mass_pos).le

theorem momentum_continuous : Continuous P.momentum :=
  continuous_const.mul continuous_id

theorem energy_continuous : Continuous P.energy :=
  (P.momentum_continuous.pow 2).div_const _

/-- The scalar multiplier `exp(-i t E(k) / ℏ)`. -/
def phase (t k : ℝ) : ℂ :=
  Complex.exp (((-t * P.energy k / P.hbar : ℝ) : ℂ) * Complex.I)

theorem phase_continuous (t : ℝ) : Continuous (P.phase t) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((continuous_const.mul P.energy_continuous).div_const _)).mul continuous_const)

@[simp] theorem norm_phase (t k : ℝ) : ‖P.phase t k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero (k : ℝ) : P.phase 0 k = 1 := by
  simp [phase]

theorem phase_add (t u k : ℝ) :
    P.phase (t + u) k = P.phase t k * P.phase u k := by
  unfold phase
  rw [← Complex.exp_add, neg_add, add_mul, add_div, Complex.ofReal_add, add_mul]

/-- Time evolution of a frequency amplitude. -/
def evolve (t : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun k => P.phase t k * ψ k

@[simp] theorem evolve_zero (ψ : ℝ → ℂ) : P.evolve 0 ψ = ψ := by
  funext k
  simp [evolve]

theorem evolve_add (t u : ℝ) (ψ : ℝ → ℂ) :
    P.evolve (t + u) ψ = P.evolve t (P.evolve u ψ) := by
  funext k
  simp only [evolve, phase_add, mul_assoc]

@[simp] theorem norm_evolve (t : ℝ) (ψ : ℝ → ℂ) (k : ℝ) :
    ‖P.evolve t ψ k‖ = ‖ψ k‖ := by
  rw [evolve, norm_mul, norm_phase, one_mul]

theorem evolve_memLp (t : ℝ) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) :
    MemLp (P.evolve t ψ) 2 volume :=
  hψ.congr_norm ((P.phase_continuous t).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (Eventually.of_forall fun k => (P.norm_evolve t ψ k).symm)

theorem evolve_congr (t : ℝ) {ψ φ : ℝ → ℂ} (h : ψ =ᵐ[volume] φ) :
    P.evolve t ψ =ᵐ[volume] P.evolve t φ := by
  filter_upwards [h] with k hk
  simp only [evolve, hk]

/-- The frequency distribution is invariant under the free phase. -/
theorem born_evolve (t : ℝ) (ψ : ℝ → ℂ) : born (P.evolve t ψ) = born ψ := by
  simp only [born, norm_evolve]

/-- The momentum distribution is the pushforward of the frequency distribution. -/
def momentumLaw (ψ : ℝ → ℂ) : Measure ℝ := (born ψ).map P.momentum

theorem momentumLaw_congr {ψ φ : ℝ → ℂ} (h : ψ =ᵐ[volume] φ) :
    P.momentumLaw ψ = P.momentumLaw φ := by
  rw [momentumLaw, momentumLaw, born_congr h]

theorem momentumLaw_real (ψ : ℝ → ℂ) {s : Set ℝ} (hs : MeasurableSet s) :
    (P.momentumLaw ψ).real s = (born ψ).real (P.momentum ⁻¹' s) := by
  simp only [momentumLaw, Measure.real, Measure.map_apply P.momentum_continuous.measurable hs]

theorem momentumLaw_probability {ψ : ℝ → ℂ} (hψ : IsProbabilityMeasure (born ψ)) :
    IsProbabilityMeasure (P.momentumLaw ψ) := by
  rw [isProbabilityMeasure_iff_real, P.momentumLaw_real ψ MeasurableSet.univ, preimage_univ]
  exact isProbabilityMeasure_iff_real.mp hψ

/-- In free motion every momentum event has its initial probability. -/
theorem momentumLaw_evolve (t : ℝ) (ψ : ℝ → ℂ) :
    P.momentumLaw (P.evolve t ψ) = P.momentumLaw ψ := by
  rw [momentumLaw, momentumLaw, born_evolve]

theorem momentum_preimage_Icc (a b : ℝ) :
    P.momentum ⁻¹' Icc (P.momentum a) (P.momentum b) = Icc a b := by
  have hc : 0 < 2 * Real.pi * P.hbar := mul_pos (mul_pos zero_lt_two Real.pi_pos) P.hbar_pos
  ext k
  simp only [mem_preimage, mem_Icc, momentum, mul_le_mul_iff_right₀ hc]

/-- The probability of a momentum interval inside the band is its fractional width. -/
theorem band_interval {K a b : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ K)
    (t : ℝ) :
    (P.momentumLaw (P.evolve t (band K))).real (Icc (P.momentum a) (P.momentum b)) =
      (b - a) / K := by
  rw [P.momentumLaw_evolve, P.momentumLaw_real _ measurableSet_Icc,
    P.momentum_preimage_Icc, band_mass hK measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc ha hb), Real.volume_real_Icc_of_le hab]

/-- A detector accepting momenta from zero through `π ℏ K` clicks with probability
one half for the freely evolving packet of bandwidth `K`. -/
theorem band_lower_half {K : ℝ} (hK : 0 < K) (t : ℝ) :
    (P.momentumLaw (P.evolve t (band K))).real (Icc 0 (Real.pi * P.hbar * K)) = 1 / 2 := by
  have h := P.band_interval hK (a := 0) (b := K / 2) le_rfl (half_pos hK).le
    (half_le_self hK.le) t
  rw [show P.momentum 0 = 0 by simp [momentum],
    show P.momentum (K / 2) = Real.pi * P.hbar * K by unfold momentum; ring] at h
  rw [h, sub_zero]
  field_simp

end FreeParticle
end QM.Wave

end
