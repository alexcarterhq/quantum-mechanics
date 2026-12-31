module

public import Physlib.Mathematics.SpecialFunctions.PhysHermite
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Ring

/-!
# Generating function for the physicists' Hermite polynomials

Taylor expansion of the entire Gaussian at a real point gives the summation
formula needed for coherent states with arbitrary complex amplitude.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open Polynomial

theorem gaussian_iteratedDeriv (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ => Complex.exp (-w ^ 2)) z =
      (-1 : ℂ) ^ n * aeval z (physHermite n) * Complex.exp (-z ^ 2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hg := ((hasDerivAt_id' z).pow 2).neg.cexp
    have hp := ((physHermite n).hasDerivAt_aeval z).const_mul ((-1 : ℂ) ^ n)
    have h := (hp.mul hg).deriv
    simp only [Pi.mul_def, Pi.neg_def, Pi.pow_def] at h
    rw [h, physHermite_succ, pow_succ (-1 : ℂ)]
    simp only [two_smul, map_sub, map_mul, map_add, aeval_X, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, mul_one]
    ring

theorem hermite_generating (x : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => (physHermite n x : ℂ) * (z ^ n / n.factorial))
      (Complex.exp (2 * (x : ℂ) * z - z ^ 2)) := by
  have hg : Differentiable ℂ (fun w : ℂ => Complex.exp (-w ^ 2)) := by fun_prop
  have h := (Complex.hasSum_taylorSeries_of_entire hg x (x - z)).mul_right
    (Complex.exp ((x : ℂ) ^ 2))
  rw [← Complex.exp_add,
    show -((x : ℂ) - z) ^ 2 + x ^ 2 = 2 * x * z - z ^ 2 by ring] at h
  refine h.congr_fun ?_
  intro n
  have he : aeval (x : ℂ) (physHermite n) = (physHermite n x : ℂ) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) x (physHermite n)
  rw [gaussian_iteratedDeriv, he, smul_eq_mul, smul_eq_mul,
    sub_right_comm, sub_self, zero_sub, neg_eq_neg_one_mul z, mul_pow,
    Complex.exp_neg]
  have h1 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h2 := inv_mul_cancel₀ (Complex.exp_ne_zero ((x : ℂ) ^ 2))
  calc
    _ = (physHermite n x : ℂ) * (z ^ n / n.factorial) *
        ((-1 : ℂ) ^ n * (-1) ^ n) *
        ((Complex.exp ((x : ℂ) ^ 2))⁻¹ * Complex.exp ((x : ℂ) ^ 2)) := by rw [h1, h2, mul_one, mul_one]
    _ = _ := by ring

end QM.Coherent
end
