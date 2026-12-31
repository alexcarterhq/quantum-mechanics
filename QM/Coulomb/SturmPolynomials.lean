module

public import QM.Coulomb.Fischer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Generating directional moments from Coulomb Sturmians

At a fixed inverse length κ, varying the nonnegative radial index gives a
triangular system. Varying the angular index and decomposing homogeneous
polynomials then gives all directional powers with the weight exp(−κr).
The argument is algebraic, so it works for any real subspace of functions.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open PhyslibAlpha PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable {d : ℕ} {κ : ℝ}

/-- A polynomial times a radial monomial and a common exponential envelope. -/
def radialPower (κ : ℝ) (j : ℕ) (P : MvPolynomial (Fin d) ℝ) (x : Space d) : ℝ :=
  Real.exp (-κ * ‖x‖) * ‖x‖ ^ j * toFun P x

theorem radial_triangular (κ : ℝ) (n α : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    (fun x : Space d => radialFactor κ n α ‖x‖ * toFun P x) =
    ∑ j ∈ Finset.range (n + 1), (laguerreCoeff n α j * (2 * κ) ^ j) • radialPower κ j P := by
  funext x
  rw [radialFactor, laguerreScaled, Polynomial.eval_comp, Polynomial.eval_C_mul,
    Polynomial.eval_X, eval_laguerre, Finset.sum_mul, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, radialPower, neg_mul, mul_pow]
  ring

/-- Invert the triangular system by subtracting the lower powers. -/
theorem radialPower_mem (hκ : 0 < κ) (S : Submodule ℝ (Space d → ℝ))
    (α : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (h : ∀ n : ℕ, (fun x => radialFactor κ n α ‖x‖ * toFun P x) ∈ S) (j : ℕ) :
    radialPower κ j P ∈ S := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have ha : laguerreCoeff j α j * (2 * κ) ^ j ≠ 0 := by
      simp only [laguerreCoeff, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (by positivity)
    have hj := h j
    rw [radial_triangular, Finset.sum_range_succ] at hj
    apply (S.smul_mem_iff ha).mp
    exact (S.add_mem_iff_right (S.sum_mem fun i hi => S.smul_mem _ (ih i
      (Finset.mem_range.mp hi)))).mp hj

/-- A subspace containing all the radial and angular Coulomb functions at
fixed scale also contains every exponentially weighted homogeneous polynomial
multiplied by any nonnegative integral power of the radius. -/
theorem homogeneous_mem (hd : 1 ≤ d) (hκ : 0 < κ) (S : Submodule ℝ (Space d → ℝ))
    (h : ∀ (n l : ℕ) (P : MvPolynomial (Fin d) ℝ), P ∈ harmonicSubmodule d l →
      (fun x => radialFactor κ n (2 * l + d - 2) ‖x‖ * toFun P x) ∈ S)
    (m : ℕ) (P : MvPolynomial (Fin d) ℝ) (hP : P.IsHomogeneous m) (j : ℕ) :
    radialPower κ j P ∈ S := by
  induction m using Nat.strong_induction_on generalizing P j with
  | ind m ih =>
    by_cases hl : m < 2
    · exact radialPower_mem hκ S (2 * m + d - 2) P (fun n => h n m P
        ⟨(MvPolynomial.mem_homogeneousSubmodule m P).mpr hP,
          LinearMap.mem_ker.mpr (polyLaplacian_eq_zero_of_lt_two hP hl)⟩) j
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    obtain ⟨A, B, ha, hb, rfl⟩ := fischer hd hP
    have e : radialPower κ j (A + rSq d * B) =
        radialPower κ j A + radialPower κ (j + 2) B := by
      funext x
      have hsq := eval_rSq x
      simp only [radialPower, Pi.add_apply, toFun, map_add, map_mul, pow_add] at hsq ⊢
      rw [hsq]
      ring
    rw [e]
    exact S.add_mem (radialPower_mem hκ S _ A (fun n => h n (l + 2) A ha) j)
      (ih l (by omega) B hb (j + 2))

theorem directional_mem (hd : 1 ≤ d) (hκ : 0 < κ) (S : Submodule ℝ (Space d → ℝ))
    (h : ∀ (n l : ℕ) (P : MvPolynomial (Fin d) ℝ), P ∈ harmonicSubmodule d l →
      (fun x => radialFactor κ n (2 * l + d - 2) ‖x‖ * toFun P x) ∈ S)
    (p : Space d) (n : ℕ) :
    (fun x => Real.exp (-κ * ‖x‖) * ⟪x,p⟫_ℝ ^ n) ∈ S := by
  obtain ⟨P, hP, he⟩ := directional_power p n
  have e : radialPower κ 0 P = (fun x => Real.exp (-κ * ‖x‖) * ⟪x,p⟫_ℝ ^ n) := by
    funext x
    simp [radialPower, he]
  rw [← e]
  exact homogeneous_mem hd hκ S h n P hP 0

end QM.Coulomb
