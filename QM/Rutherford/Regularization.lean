module

public import QM.Rutherford.Moments
import Mathlib.Tactic.Linarith

/-!
# Subtracting the forward value before angular integration
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory Finset Complex

/-- The finite part at u = 0. The forward value is accounted for exactly.
When Re s > 0 this is the ordinary integral against s u^(s−1). -/
def finitePart (s : ℂ) (p : ℂ → ℂ) : ℂ :=
  p 0 + s * ∫ u : ℝ in 0..1, (u : ℂ) ^ (s-1) * (p u - p 0)

def term (s : ℂ) (l k : ℕ) (u : ℝ) : ℂ :=
  coefficient l (k+1) * (u : ℂ) ^ (s + (k : ℂ))

theorem subtracted_sum (s : ℂ) (l : ℕ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ)^(s-1) * (angular l u - angular l 0) = ∑ k ∈ range l, term s l k u := by
  rw [angular_forward,angular_eq,sum_range_succ',coefficient_zero,pow_zero,one_mul,
    add_sub_cancel_right,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change _ * (coefficient l (k+1) * (u : ℂ) ^ (k+1 : ℕ)) = _
  rw [mul_left_comm,← cpow_natCast,← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')]
  unfold term
  congr 2
  push_cast
  ring

theorem term_integrable {s : ℂ} (hs : 0 ≤ s.re) (l k : ℕ) :
    IntervalIntegrable (term s l k) volume 0 1 := by
  unfold term
  apply IntervalIntegrable.const_mul
  apply intervalIntegral.intervalIntegrable_cpow'
  simp only [add_re,natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem subtracted_integrable {s : ℂ} (hs : 0 ≤ s.re) (l : ℕ) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ)^(s-1) * (angular l u - angular l 0)) volume 0 1 := by
  refine IntervalIntegrable.congr ?_ (IntervalIntegrable.sum (range l)
    (f := term s l) (fun k _ => term_integrable hs l k))
  rw [Set.uIoc_of_le zero_le_one]
  intro u hu
  rw [Finset.sum_apply]
  exact (subtracted_sum s l hu.1).symm

theorem term_integral {s : ℂ} (hs : 0 ≤ s.re) (l k : ℕ) :
    s * (∫ u : ℝ in 0..1, term s l k u) = coefficient l (k+1) * weight s (k+1) := by
  have hr : -1 < (s + (k : ℂ)).re := by
    simp only [add_re,natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn := shifted_ne hs (Nat.succ_ne_zero k)
  rw [Nat.cast_succ,← add_assoc] at hn
  unfold term
  rw [intervalIntegral.integral_const_mul,integral_cpow (Or.inl hr),ofReal_zero,
    ofReal_one,one_cpow,zero_cpow hn,sub_zero]
  simp only [weight, Nat.succ_ne_zero,↓reduceIte,Nat.cast_add,Nat.cast_one]
  rw [← add_assoc]
  ring

theorem finitePart_angular {s : ℂ} (hs : 0 ≤ s.re) (l : ℕ) :
    finitePart s (angular l) = moment s l := by
  have he : (∫ u : ℝ in 0..1, (u : ℂ) ^ (s-1) * (angular l u - angular l 0)) =
      ∫ u : ℝ in 0..1, ∑ k ∈ range l, term s l k u := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le zero_le_one]
    exact Filter.Eventually.of_forall fun u hu => subtracted_sum s l hu.1
  rw [finitePart,he,intervalIntegral.integral_finsetSum (f := term s l)
    (fun k _ => term_integrable hs l k),mul_sum,moment,sum_range_succ',
    angular_forward,coefficient_zero,weight_zero,one_mul,add_comm]
  exact congrArg (fun z : ℂ => z + 1) (sum_congr rfl fun k _ => term_integral hs l k)

end QM.Rutherford
