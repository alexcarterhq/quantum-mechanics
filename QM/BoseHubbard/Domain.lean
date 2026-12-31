module

public import QM.BoseHubbard.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common domain for hopping and interaction

D(N²) is given by the fourth moment of total number. For arbitrary
real couplings it is included in both individual operator domains and
the domain of the closed sum, with explicit coefficient estimates.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

variable {ι : Type*} [Fintype ι]

def numberSquared (ι : Type*) [Fintype ι] : Operator ι :=
  diagonal (fun n => (grade n : ℝ) ^ 2)

theorem numberSquared_domain (x : Space ι) :
    x ∈ (numberSquared ι).domain ↔
      Summable (fun n => ((grade n : ℝ) ^ 2) ^ 2 * ‖x n‖ ^ 2) := diagonal_domain _ x

theorem numberSquared_le_number : (numberSquared ι).domain ≤ (number ι).domain := by
  intro x hx
  rw [number_domain]
  refine ((numberSquared_domain x).mp hx).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h : grade n = 0 ∨ 1 ≤ grade n := by omega
  rcases h with h | h
  · simp [h]
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast h) (by decide)

theorem twice_number_domain (x : (number ι).domain) :
    number ι x ∈ (number ι).domain ↔ x.val ∈ (numberSquared ι).domain := by
  rw [number_domain, numberSquared_domain]
  simp only [number_apply, norm_mul, mul_pow, Complex.norm_natCast]
  simp only [sq, mul_assoc]

theorem numberSquared_apply (x : (numberSquared ι).domain) (n : Occupation ι) :
    numberSquared ι x n = (((grade n : ℝ) ^ 2 : ℝ) : ℂ) * x.val n :=
  diagonal_apply _ _ _

theorem numberSquared_eq : numberSquared ι = number ι ∘ᵣ number ι := by
  apply LinearPMap.ext
  · ext x
    rw [LinearPMap.mem_compRestricted_domain_iff]
    constructor
    · intro hx
      exact ⟨numberSquared_le_number hx, (twice_number_domain _).mpr hx⟩
    rintro ⟨_, h⟩
    exact (twice_number_domain _).mp h
  intro x hx hy
  apply lp.ext
  funext n
  rw [numberSquared_apply, LinearPMap.compRestricted_apply, number_apply]
  change (((grade n : ℝ) ^ 2 : ℝ) : ℂ) * x n =
    (grade n : ℂ) * number ι ⟨x, hy.2⟩ n
  rw [number_apply, Complex.ofReal_pow, Complex.ofReal_natCast, sq, mul_assoc]

theorem pair_nonneg (l : ℕ) : 0 ≤ (l : ℝ) * (l - 1) := by
  by_cases h : l = 0
  · simp [h]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

theorem pair_upper (i : ι) (n : Occupation ι) :
    (n i : ℝ) * (n i - 1) ≤ (grade n : ℝ) ^ 2 := by
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (le_grade n i)) 2)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)

theorem interaction_bound (U : ι → ℝ) (n : Occupation ι) :
    |interaction U n| ≤ (∑ i, |U i / 2|) * (grade n : ℝ) ^ 2 := by
  rw [interaction, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pair_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pair_upper i n) (abs_nonneg _)

theorem numberSquared_le_potential (U : ι → ℝ) :
    (numberSquared ι).domain ≤ (diagonal (interaction U)).domain := by
  intro x hx
  rw [diagonal_domain]
  refine (((numberSquared_domain x).mp hx).mul_left ((∑ i, |U i / 2|) ^ 2)).of_nonneg_of_le
    (fun _ => by positivity) fun n => ?_
  rw [← mul_assoc, ← mul_pow (∑ i, |U i / 2|), ← sq_abs (interaction U n)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (interaction_bound U n) 2) (sq_nonneg _)

variable [DecidableEq ι]

theorem numberSquared_le (A : Matrix ι ι ℂ) (U : ι → ℝ) :
    (numberSquared ι).domain ≤ (hamiltonian A U).domain := by
  intro x hx
  obtain ⟨v, hv, _⟩ := (hamiltonian A U).mem_graph_iff.mp
    (sum_graph A U x (number_domain_le_dGamma A (numberSquared_le_number hx))
      (numberSquared_le_potential U hx))
  change v.val = x at hv
  exact hv ▸ v.property

theorem numberSquared_blocks (x : Space ι) :
    x ∈ (numberSquared ι).domain ↔
      Summable (fun k : ℕ => ((k : ℝ) ^ 2 * ‖coordinates ι k x‖) ^ 2) := by
  rw [numberSquared_domain, summable_by_grade (fun _ => by positivity)]
  suffices he : ∀ k : ℕ, (∑ n ∈ Finset.univ.piAntidiag k,
      ((grade n : ℝ) ^ 2) ^ 2 * ‖x n‖ ^ 2) = ((k : ℝ) ^ 2 * ‖coordinates ι k x‖) ^ 2 by
    rw [funext he]
  intro k
  rw [mul_pow, coordinates_born, number_probability, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [show grade n = k from (Finset.mem_piAntidiag.mp hn).1]

end QM.BoseHubbard
end
