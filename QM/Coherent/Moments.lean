module

public import QM.Coherent.Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Position moments of the coherent wave packet

The first and second position moments are evaluated by integration in
position space. They agree with the ladder-operator calculations.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open MeasureTheory Polynomial

private theorem first_gaussian :
    (∫ u : ℝ, u * Real.exp (-u ^ 2)) = 0 := by
  have h := physHermite_orthogonal (show 1 ≠ (0 : ℕ) by decide)
  have he (u : ℝ) : (physHermite 1 u * physHermite 0 u) * Real.exp (-u ^ 2) =
      2 * (u * Real.exp (-u ^ 2)) := by simp [map_ofNat, mul_assoc]
  simp_rw [he] at h
  rw [integral_const_mul] at h
  linarith

private theorem second_gaussian :
    (∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2)) = Real.sqrt Real.pi / 2 := by
  have h := physHermite_norm 1
  have he (u : ℝ) : (physHermite 1 u * physHermite 1 u) * Real.exp (-u ^ 2) =
      4 * (u ^ 2 * Real.exp (-u ^ 2)) := by
    simp [map_ofNat]
    ring
  simp_rw [he] at h
  rw [integral_const_mul, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h
  linarith

private theorem shifted_integral (f : ℝ → ℝ) (c w : ℝ) (hw : 0 < w) :
    (∫ x, f ((x - c) / w)) = w * ∫ u, f u := by
  rw [integral_sub_right_eq_self (fun x => f (x / w)) c, Measure.integral_comp_div,
    abs_of_pos hw, smul_eq_mul]

variable (Q : QM.Wave.Oscillator)

/-- The standard deviation of position. -/
def width : ℝ := lengthScale Q.hbar Q.mass Q.omega

theorem width_pos : 0 < width Q := by
  have hm := Q.mass_pos
  have hw := Q.omega_pos
  have hh := Q.hbar_pos
  unfold width lengthScale
  positivity

theorem width_eq : Q.reference.ξ = Real.sqrt 2 * width Q := by
  apply mul_left_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
  rw [length_relation, ← mul_assoc, Real.mul_self_sqrt (by positivity), width]

theorem width_sq : Q.reference.ξ ^ 2 = 2 * width Q ^ 2 := by
  rw [width_eq, mul_pow, Real.sq_sqrt (by positivity)]

/-- For a real label, the initial velocity vanishes and the center executes
cosine motion with no change of width. -/
theorem real_displacement_density (a t x : ℝ) :
    density Q a t x = (width Q * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((x - 2 * width Q * a * Real.cos (Q.omega * t)) ^ 2 /
        (2 * width Q ^ 2))) := by
  rw [density, center, meanX_cos_sin, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, ← mul_assoc (2 * lengthScale Q.hbar Q.mass Q.omega) a, div_pow, width_sq,
    Real.sqrt_mul (by positivity), width_eq, width]
  ring_nf

private theorem first_integrand (α : ℂ) (t : ℝ) :
    (fun x => (x - center Q α t) * density Q α t x) =
      fun x => (Real.sqrt Real.pi)⁻¹ * (((x - center Q α t) / Q.reference.ξ) *
        Real.exp (-((x - center Q α t) / Q.reference.ξ) ^ 2)) := by
  funext x
  rw [density]
  ring

theorem centered_integrable (α : ℂ) (t : ℝ) :
    Integrable (fun x => (x - center Q α t) * density Q α t x) := by
  have h : Integrable (fun u : ℝ => u * Real.exp (-u ^ 2)) := by
    simpa using integrable_mul_exp_neg_mul_sq zero_lt_one
  rw [first_integrand]
  exact ((h.comp_div Q.reference.ξ_ne_zero).comp_sub_right _).const_mul _

theorem density_centered (α : ℂ) (t : ℝ) :
    (∫ x, (x - center Q α t) * density Q α t x) = 0 := by
  rw [first_integrand, integral_const_mul,
    shifted_integral (fun u => u * Real.exp (-u ^ 2)) _ _ Q.reference.ξ_pos, first_gaussian]
  ring

theorem density_mean (α : ℂ) (t : ℝ) :
    (∫ x, x * density Q α t x) = center Q α t := by
  have hi : Integrable (density Q α t) := Integrable.of_integral_ne_zero
    (by rw [density_integral]; exact one_ne_zero)
  rw [show (fun x => x * density Q α t x) =
    fun x => (x - center Q α t) * density Q α t x + center Q α t * density Q α t x by
      funext x; ring,
    integral_add (centered_integrable Q α t) (hi.const_mul _), density_centered,
    integral_const_mul, density_integral, zero_add, mul_one]

theorem density_variance (α : ℂ) (t : ℝ) :
    (∫ x, (x - center Q α t) ^ 2 * density Q α t x) = width Q ^ 2 := by
  have hx := Q.reference.ξ_ne_zero
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have he : (fun x => (x - center Q α t) ^ 2 * density Q α t x) =
      fun x => (Q.reference.ξ / Real.sqrt Real.pi) *
        (((x - center Q α t) / Q.reference.ξ) ^ 2 *
        Real.exp (-((x - center Q α t) / Q.reference.ξ) ^ 2)) := by
    funext x
    rw [density]
    field_simp
  rw [he, integral_const_mul,
    shifted_integral (fun u => u ^ 2 * Real.exp (-u ^ 2)) _ _ Q.reference.ξ_pos, second_gaussian]
  field_simp
  exact width_sq Q

theorem density_standard_deviation (α : ℂ) (t : ℝ) :
    Real.sqrt (∫ x, (x - center Q α t) ^ 2 * density Q α t x) = width Q := by
  rw [density_variance, Real.sqrt_sq (width_pos Q).le]

theorem position_integral (α : ℂ) (t : ℝ) :
    (∫ x, x * ‖wave Q α t x‖ ^ 2) = meanX (width Q) Q.omega α t := by
  refine Eq.trans (b := ∫ x, x * density Q α t x) (integral_congr_ae ?_) (density_mean Q α t)
  filter_upwards [wave_density Q α t] with x hx
  rw [hx]

theorem position_variance_integral (α : ℂ) (t : ℝ) :
    (∫ x, (x - meanX (width Q) Q.omega α t) ^ 2 * ‖wave Q α t x‖ ^ 2) = width Q ^ 2 := by
  refine Eq.trans (b := ∫ x, (x - center Q α t) ^ 2 * density Q α t x)
    (integral_congr_ae ?_) (density_variance Q α t)
  filter_upwards [wave_density Q α t] with x hx
  rw [hx]
  rfl

end QM.Coherent
end
