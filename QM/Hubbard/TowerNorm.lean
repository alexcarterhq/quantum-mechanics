module

public import QM.Hubbard.EtaAlgebra
public import QM.Hubbard.Tower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Finite η tower, including endpoints

The lowering identity gives the exact squared norm as n! times the
falling factorial of the site count. There are exactly L+1 nonzero
states from the vacuum, orthogonal even at the degeneracy μ = U/2.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {χ : ι → ℂ}

@[simp] theorem etaMinus_vacuum (χ : ι → ℂ) :
    etaMinus χ (vacuum (Mode ι)) = 0 := by
  simp [etaMinus_sum, _root_.sum_apply, smul_apply]

theorem lower_tower (hu : UnitWeights χ) (n : ℕ) :
    etaMinus χ (tower χ (n+1)) =
      (((n : ℂ) + 1) * (Fintype.card ι - (n : ℂ))) • tower χ n := by
  induction n with
  | zero =>
    rw [tower_succ, tower_zero, bracket_apply, eta_commutator hu, etaMinus_vacuum,
      map_zero, zero_add, sub_apply, smul_apply]
    simp [vacuum, number_ket]
  | succ n ih =>
    rw [tower_succ χ (n+1), bracket_apply, ih, map_smul, ← tower_succ χ n,
      eta_commutator hu, sub_apply, smul_apply, number_tower, Nat.cast_succ]
    change _ + ((Fintype.card ι : ℂ) • tower χ (n+1) - _) = _
    module

theorem eta_pairing (χ : ι → ℂ) (x y : State ι) :
    ⟪etaPlus χ x, y⟫_ℂ = ⟪x, etaMinus χ y⟫_ℂ := by
  rw [etaMinus, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem tower_norm_step (hu : UnitWeights χ) (n : ℕ) :
    ‖tower χ (n+1)‖ ^ 2 =
      ((n : ℝ) + 1) * (Fintype.card ι - (n : ℝ)) * ‖tower χ n‖ ^ 2 := by
  have he := eta_pairing χ (tower χ n) (tower χ (n+1))
  rw [← tower_succ, lower_tower hu, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at he
  apply Complex.ofReal_injective
  push_cast
  exact he

theorem tower_norm_sq (hu : UnitWeights χ) (n : ℕ) :
    ‖tower χ n‖ ^ 2 = (n.factorial : ℝ) * (Fintype.card ι).descFactorial n := by
  induction n with
  | zero => simp [vacuum]
  | succ n ih =>
    rw [tower_norm_step hu, ih, Nat.factorial_succ, Nat.descFactorial_succ]
    by_cases hn : n ≤ Fintype.card ι
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_add_one]
      ring
    simp [Nat.descFactorial_of_lt (lt_of_not_ge hn)]

theorem tower_zero_iff (hu : UnitWeights χ) (n : ℕ) :
    tower χ n = 0 ↔ Fintype.card ι < n := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, tower_norm_sq hu, mul_eq_zero]
  simp [Nat.descFactorial_eq_zero_iff_lt, Nat.factorial_ne_zero]

theorem tower_nonzero (hu : UnitWeights χ) {n : ℕ} (hn : n ≤ Fintype.card ι) :
    tower χ n ≠ 0 := fun he => hn.not_gt ((tower_zero_iff hu n).mp he)

theorem tower_orthogonal (χ : ι → ℂ) {m n : ℕ} (hne : m ≠ n) :
    ⟪tower χ m, tower χ n⟫_ℂ = 0 := by
  have he : ⟪tower χ m, number (Mode ι) (tower χ n)⟫_ℂ =
      ⟪number (Mode ι) (tower χ m), tower χ n⟫_ℂ := by
    rw [← (number_selfAdjoint _).star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (number_selfAdjoint _).star_eq]
  rw [number_tower, number_tower, inner_smul_left, inner_smul_right, map_mul,
    map_ofNat, map_natCast] at he
  by_contra hn
  exact hne (Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (mul_right_cancel₀ hn he.symm)))

/-- The normalization is taken on the physical range 0,...,L. -/
def etaState (χ : ι → ℂ) (n : Count ι) : State ι :=
  (‖tower χ n.val‖ : ℂ)⁻¹ • tower χ n.val

theorem etaState_norm (hu : UnitWeights χ) (n : Count ι) : ‖etaState χ n‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (tower_nonzero hu (Nat.lt_succ_iff.mp n.isLt))
  rw [etaState, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

theorem etaState_orthonormal (hu : UnitWeights χ) : Orthonormal ℂ (etaState χ) := by
  refine ⟨etaState_norm hu, ?_⟩
  intro m n hmn
  rw [etaState, etaState, inner_smul_left, inner_smul_right, tower_orthogonal χ
    (show m.val ≠ n.val from fun he => hmn (Fin.ext he)), mul_zero, mul_zero]

theorem etaState_number (χ : ι → ℂ) (n : Count ι) :
    number (Mode ι) (etaState χ n) = (2 * (n.val : ℂ)) • etaState χ n := by
  rw [etaState, map_smul, number_tower, smul_comm]

theorem etaState_pairs (χ : ι → ℂ) (n : Count ι) :
    interaction ι (etaState χ n) = (n.val : ℂ) • etaState χ n := by
  rw [etaState, map_smul, interaction_tower, smul_comm]

theorem etaState_energy {G : Bonds ι} (hc : Staggered G χ) (t : Couplings ι)
    (U μ : ℝ) (n : Count ι) :
    grand G t U μ (etaState χ n) = ((n.val * (U-2*μ) : ℝ) : ℂ) • etaState χ n := by
  rw [etaState, map_smul, grand_tower hc, smul_comm]

end QM.Hubbard
end
