module

public import QM.Hubbard.PairMoments
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solution of the pair moment recurrences

All identities use products with the site count, so they include
the degenerate cases of zero or one site without division.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Moments

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {χ : ι → ℂ}

theorem density_identity (hu : UnitWeights χ) (p : ι) (n : ℕ) :
    (Fintype.card ι : ℂ) * density p (tower χ n) = (n : ℂ) * mass (tower χ n) := by
  induction n with
  | zero => simp [density, vacuum, doublon_ket]
  | succ n ih =>
    rw [density_step hu, mass_step hu, Nat.cast_succ]
    linear_combination -(((n : ℂ) + 1) ^ 2) * ih

theorem pair_identities (hu : UnitWeights χ) (n : ℕ) :
    ∀ p q : ι, p ≠ q →
    (Fintype.card ι : ℂ) * (Fintype.card ι - (1 : ℂ)) * joint p q (tower χ n) =
      (n : ℂ) * (n - (1 : ℂ)) * mass (tower χ n) ∧
    (Fintype.card ι : ℂ) * (Fintype.card ι - (1 : ℂ)) * coherence χ p q (tower χ n) =
      (n : ℂ) * (Fintype.card ι - (n : ℂ)) * mass (tower χ n) := by
  induction n with
  | zero =>
    intro p q _
    simp [joint, coherence, weightedRemove, smul_apply]
    simp [vacuum, doublon_ket]
  | succ n ih =>
    intro p q hpq
    rw [joint_step χ hpq, coherence_step hu, mass_step hu, Nat.cast_succ]
    constructor
    · linear_combination ((n : ℂ) + 1) ^ 2 * (ih q p hpq.symm).2
    linear_combination ((n : ℂ) + 1) ^ 2 * (ih p q hpq).1 -
      ((n : ℂ) + 1) ^ 2 * (Fintype.card ι - (1 : ℂ)) * (density_identity hu p n) -
      ((n : ℂ) + 1) ^ 2 * (Fintype.card ι - (1 : ℂ)) * (density_identity hu q n)

private theorem normalize (hu : UnitWeights χ) (n : Count ι) (A B : Observable ι) {a b : ℂ}
    (he : a * ⟪A (tower χ n.val),B (tower χ n.val)⟫_ℂ = b * mass (tower χ n.val)) :
    a * ⟪A (etaState χ n),B (etaState χ n)⟫_ℂ = b := by
  have hn : mass (etaState χ n) = 1 := by
    rw [mass, inner_self_eq_norm_sq_to_K, etaState_norm hu]
    simp
  calc
    _ = b * mass (etaState χ n) := by
      simp only [mass, etaState, map_smul, inner_smul_left, inner_smul_right]
      rw [mass] at he
      linear_combination conj ((‖tower χ n.val‖ : ℂ)⁻¹) *
        ((‖tower χ n.val‖ : ℂ)⁻¹) * he
    _ = b := by rw [hn, mul_one]

theorem density_state (hu : UnitWeights χ) (n : Count ι) (p : ι) :
    (Fintype.card ι : ℂ) * density p (etaState χ n) = (n.val : ℂ) :=
  normalize hu n 1 (doublon p) (density_identity hu p n.val)

theorem joint_state (hu : UnitWeights χ) (n : Count ι) {p q : ι} (hpq : p ≠ q) :
    (Fintype.card ι : ℂ) * (Fintype.card ι - (1 : ℂ)) * joint p q (etaState χ n) =
      (n.val : ℂ) * (n.val - (1 : ℂ)) :=
  normalize hu n (doublon p) (doublon q) (pair_identities hu n.val p q hpq).1

theorem coherence_state (hu : UnitWeights χ) (n : Count ι) {p q : ι} (hpq : p ≠ q) :
    (Fintype.card ι : ℂ) * (Fintype.card ι - (1 : ℂ)) * coherence χ p q (etaState χ n) =
      (n.val : ℂ) * (Fintype.card ι - (n.val : ℂ)) :=
  normalize hu n (weightedRemove χ p) (weightedRemove χ q) (pair_identities hu n.val p q hpq).2

end Moments

end QM.Hubbard
end
