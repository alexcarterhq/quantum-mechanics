module

public import QM.Coherent.Hermite
public import QM.Coherent.State
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Eigenfunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Summing the Hermite wavefunctions pointwise

The closed expression includes the complex phase. Its squared modulus
is a Gaussian of width independent of the coherent label.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open QuantumMechanics.OneDimension

private theorem sqrt_two_pow (n : ℕ) : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

private theorem hermite_denominator (n : ℕ) :
    (Real.sqrt n.factorial : ℂ) * Real.sqrt (2 ^ n * n.factorial) =
    (Real.sqrt 2 : ℂ) ^ n * n.factorial := by
  rw [← Complex.ofReal_mul, Real.sqrt_mul (by positivity), sqrt_two_pow,
    mul_left_comm, Real.mul_self_sqrt (by positivity), Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]

variable (R : HarmonicOscillator)

/-- Coherent wavefunction in terms of the oscillator ground state. -/
def gaussian (α : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (-intensity α / 2) : ℂ) * R.eigenfunction 0 x *
    Complex.exp (2 * ((x / R.ξ : ℝ) : ℂ) * (α / (Real.sqrt 2 : ℂ)) -
      (α / (Real.sqrt 2 : ℂ)) ^ 2)

theorem gaussian_series (α : ℂ) (x : ℝ) :
    HasSum (fun n => amplitude α n * R.eigenfunction n x) (gaussian R α x) := by
  refine ((hermite_generating (x / R.ξ) (α / (Real.sqrt 2 : ℂ))).mul_left
    ((Real.exp (-intensity α / 2) : ℂ) * R.eigenfunction 0 x)).congr_fun ?_
  intro n
  rw [R.eigenfunction_eq_mul_eigenfunction_zero n, amplitude, Complex.ofReal_div,
    Complex.ofReal_one, div_pow, div_div, ← hermite_denominator]
  ring

private theorem sqrt_two_half (α : ℂ) :
    α / (Real.sqrt 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * α := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  apply (div_eq_iff (by exact Complex.ofReal_ne_zero.mpr (by positivity))).mpr
  rw [show (Real.sqrt 2 : ℂ) / 2 * α * Real.sqrt 2 = (Real.sqrt 2 : ℂ) ^ 2 / 2 * α by ring, h]
  ring

private theorem gaussian_exponent (α : ℂ) (u : ℝ) :
    -intensity α + -u ^ 2 + 2 *
      (2 * (u : ℂ) * (α / (Real.sqrt 2 : ℂ)) - (α / (Real.sqrt 2 : ℂ)) ^ 2).re =
        -(u - Real.sqrt 2 * α.re) ^ 2 := by
  rw [sqrt_two_half, intensity, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem gaussian_density (α : ℂ) (x : ℝ) :
    ‖gaussian R α x‖ ^ 2 = (Real.sqrt Real.pi * R.ξ)⁻¹ *
      Real.exp (-(x / R.ξ - Real.sqrt 2 * α.re) ^ 2) := by
  have hm : 0 ≤ Real.sqrt Real.pi * R.ξ :=
    mul_nonneg (Real.sqrt_nonneg _) R.ξ_pos.le
  rw [gaussian, norm_mul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, R.eigenfunction_point_norm_sq, Complex.norm_exp,
    show (Polynomial.physHermite 0) (x / R.ξ) = 1 by simp,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, div_one, one_mul,
    one_div, inv_pow, Real.sq_sqrt hm, one_pow, one_mul,
    sq (Real.exp (-intensity α / 2)), ← Real.exp_add, add_halves,
    sq (Real.exp _), ← Real.exp_add, ← two_mul,
    show -x ^ 2 / R.ξ ^ 2 = -(x / R.ξ) ^ 2 by rw [div_pow, neg_div]]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    gaussian_exponent]

end QM.Coherent
end
