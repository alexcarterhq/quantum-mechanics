module

public import QM.Rutherford.Legendre
import Mathlib.Tactic.LinearCombination

/-!
# Regularized Mellin moments of shifted Legendre polynomials
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open Finset Complex

/-- The normalized moment of the monomial u^k under s u^(s−1). The
constant monomial retains its weight at s = 0 by continuity. -/
def weight (s : ℂ) (k : ℕ) : ℂ := if k = 0 then 1 else s / (s+k)

@[simp] theorem weight_zero (s : ℂ) : weight s 0 = 1 := by simp [weight]

theorem shifted_ne {s : ℂ} (hs : 0 ≤ s.re) {k : ℕ} (hk : k ≠ 0) : s + k ≠ 0 := by
  have h : 0 < (s + k).re := by
    rw [add_re,natCast_re]
    exact add_pos_of_nonneg_of_pos hs (by exact_mod_cast Nat.pos_of_ne_zero hk)
  exact fun hz => h.ne' (by rw [hz,zero_re])

theorem weight_mul {s : ℂ} (hs : 0 ≤ s.re) (k : ℕ) : (s+k)*weight s k = s := by
  by_cases hk : k = 0
  · simp [hk]
  simp only [weight,hk,↓reduceIte,mul_div_cancel₀ _ (shifted_ne hs hk)]

def moment (s : ℂ) (l : ℕ) : ℂ := ∑ k ∈ range (l+1), coefficient l k * weight s k

@[simp] theorem moment_zero (s : ℂ) : moment s 0 = 1 := by simp [moment]

theorem weighted_step {s : ℂ} (hs : 0 ≤ s.re) (l k : ℕ) (hk : k ≤ l+1) :
    ((l : ℂ)+1+s)*(coefficient (l+1) k * weight s k) -
      ((l : ℂ)+1-s)*(coefficient l k * weight s k) =
    (coefficient (l+1) k + coefficient l k) * s := by
  linear_combination (coefficient (l+1) k + coefficient l k) * weight_mul hs k -
    weight s k * coefficient_step l k hk

theorem moment_range (s : ℂ) (l : ℕ) :
    moment s l = ∑ k ∈ range (l+2), coefficient l k * weight s k := by
  rw [moment,sum_range_succ _ (l+1),coefficient_next,zero_mul,add_zero]

theorem moment_recurrence {s : ℂ} (hs : 0 ≤ s.re) (l : ℕ) :
    ((l : ℂ)+1+s) * moment s (l+1) = ((l : ℂ)+1-s) * moment s l := by
  rw [← sub_eq_zero,moment_range s l,moment,mul_sum,mul_sum,← sum_sub_distrib]
  have he : (∑ k ∈ range (l+2), coefficient l k) = (-1 : ℂ)^l := by
    rw [sum_range_succ _ (l+1),coefficient_next,add_zero,coefficient_sum]
  calc
    _ = ∑ k ∈ range (l+2), (coefficient (l+1) k + coefficient l k) * s :=
      sum_congr rfl (fun k hk => weighted_step hs l k (Nat.le_of_lt_succ (mem_range.mp hk)))
    _ = 0 := by
      rw [← sum_mul,sum_add_distrib,coefficient_sum (l+1),he,pow_succ]
      ring

/-- The angular moments reproduce every partial-wave phase, including
the zero-coupling limit where the normalized law is a point mass. -/
theorem phase_moment (η : ℝ) (l : ℕ) :
    partialS η 0 * moment (-I * (η : ℂ)) l = partialS η l := by
  induction l with
  | zero => rw [moment_zero,mul_one]
  | succ l ih =>
    have hm := moment_recurrence (s := -I * (η : ℂ)) (by simp) l
    rw [neg_mul,← sub_eq_add_neg,sub_neg_eq_add] at hm
    have hne : (l : ℂ)+1-I*(η : ℂ) ≠ 0 :=
      fun hz => (lower_re η l).ne' (by rw [hz,zero_re])
    rw [partialS_succ,← ih,div_mul_eq_mul_div,eq_div_iff hne]
    rw [neg_mul]
    linear_combination partialS η 0 * hm

end QM.Rutherford
