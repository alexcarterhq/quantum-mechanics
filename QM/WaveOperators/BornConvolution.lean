module

public import QM.WaveOperators.BornSeries
import Mathlib.Tactic.Ring

/-!
# Combining incoming and outgoing expansions

With the inner product conjugate-linear in the first variable and the
coupling real, the coefficient of order `n` is the Cauchy product. Keeping
the exact tails in just one factor per summand controls the truncation
error with no growth from the interacting propagators.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {f g r s : ℕ → E} {c K A B X Y : ℝ}

/-- Pair exact truncation tails without multiplying two higher-order errors.
When `r = f` and `s = g` this is the usual coefficient convolution. -/
def pairTerms (f r s : ℕ → E) (n : ℕ) : ℂ :=
  ⟪r n, s 0⟫_ℂ + ∑ i ∈ Finset.range n, ⟪f i, s (n-i)⟫_ℂ

theorem pairTerms_eq (f g : ℕ → E) (n : ℕ) :
    pairTerms f f g n = ∑ i ∈ Finset.range (n+1), ⟪f i, g (n-i)⟫_ℂ := by
  rw [pairTerms, Finset.sum_range_succ, Nat.sub_self, add_comm]

theorem pairTerms_step
    (hf : ∀ n, r n = f n + (c : ℂ) • r (n+1))
    (hg : ∀ n, s n = g n + (c : ℂ) • s (n+1)) (n : ℕ) :
    pairTerms f r s n = pairTerms f f g n + (c : ℂ) • pairTerms f r s (n+1) := by
  have hm : ∀ i ≤ n, ⟪f i, s (n-i)⟫_ℂ =
      ⟪f i, g (n-i)⟫_ℂ + (c : ℂ) * ⟪f i, s (n+1-i)⟫_ℂ := by
    intro i hi
    rw [hg (n-i), inner_add_right, inner_smul_right, show n-i+1 = n+1-i by omega]
  have hsum : ∑ i ∈ Finset.range n, ⟪f i, s (n-i)⟫_ℂ =
      (∑ i ∈ Finset.range n, ⟪f i, g (n-i)⟫_ℂ) +
      (c : ℂ) * ∑ i ∈ Finset.range n, ⟪f i, s (n+1-i)⟫_ℂ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hm i (Finset.mem_range.mp hi).le
  have hn := hm n le_rfl
  rw [Nat.sub_self] at hn
  rw [pairTerms, pairTerms, pairTerms, hf, inner_add_left, inner_smul_left,
    Complex.conj_ofReal, hn, hsum, Finset.sum_range_succ, smul_eq_mul]
  ring

/-- Majorant at order `n+2`. `X,Y` are initial norms, `A,B` first-order
contact bounds and `K` the dimensionless kernel integral. -/
def pairBound (K X Y A B : ℝ) (n : ℕ) : ℝ :=
  K ^ (n+1) * (A * Y + X * B) + (n+1 : ℝ) * K ^ n * A * B

theorem pairTerms_bound (hf : ‖f 0‖ ≤ X) (hs : ‖s 0‖ ≤ Y)
    (lf : ∀ n : ℕ, ‖f (n+1)‖ ≤ K ^ n * A)
    (lr : ∀ n : ℕ, ‖r (n+1)‖ ≤ K ^ n * A)
    (ls : ∀ n : ℕ, ‖s (n+1)‖ ≤ K ^ n * B) (n : ℕ) :
    ‖pairTerms f r s (n+2)‖ ≤ pairBound K X Y A B n := by
  have hm : ∀ i ∈ Finset.range (n+1),
      ‖⟪f (i+1), s (n+2-(i+1))⟫_ℂ‖ ≤ K ^ n * A * B := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n+2-(i+1) = n-i+1 by omega]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (lf i) (ls (n-i))
      (norm_nonneg _) ((norm_nonneg _).trans (lf i))).trans_eq ?_)
    rw [mul_mul_mul_comm, ← pow_add, show i + (n-i) = n by omega, mul_assoc]
  have hsum := (norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul (Finset.range (n+1)) _ _ hm)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hfirst := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul (lr (n+1)) hs
    (norm_nonneg _) ((norm_nonneg _).trans (lr (n+1))))
  have hlast := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul hf (ls (n+1))
    (norm_nonneg _) ((norm_nonneg _).trans hf))
  rw [pairTerms, Finset.sum_range_succ', Nat.sub_zero]
  refine (norm_add_le _ _).trans ((add_le_add hfirst
    ((norm_add_le _ _).trans (add_le_add hsum hlast))).trans_eq ?_)
  unfold pairBound
  ring

theorem summable_pairBound (X Y A B : ℝ) (hK : 0 ≤ K) (hc : |c| * K < 1) :
    Summable fun n : ℕ => |c| ^ (n+2) * pairBound K X Y A B n := by
  have h := mul_nonneg (abs_nonneg c) hK
  have h₀ := summable_geometric_of_lt_one h hc
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖|c| * K‖ < 1 by rwa [Real.norm_of_nonneg h])
  convert (((h₀.mul_right (K * (A * Y + X * B))).add
    ((h₁.add h₀).mul_right (A * B))).mul_left (|c| ^ 2)) using 1
  ext n
  simp only [pairBound, pow_add, mul_pow, pow_one]
  ring

theorem pairTerms_summable (hf : ‖f 0‖ ≤ X) (hs : ‖s 0‖ ≤ Y)
    (lf : ∀ n : ℕ, ‖f (n+1)‖ ≤ K ^ n * A)
    (lr : ∀ n : ℕ, ‖r (n+1)‖ ≤ K ^ n * A)
    (ls : ∀ n : ℕ, ‖s (n+1)‖ ≤ K ^ n * B)
    (hK : 0 ≤ K) (hc : |c| * K < 1) :
    Summable fun n : ℕ => ‖(c : ℂ) ^ n • pairTerms f r s n‖ := by
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_pairBound X Y A B hK hc)
  intro n
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pairTerms_bound hf hs lf lr ls n) (by positivity)

end QM.WaveOperators.Localizer
