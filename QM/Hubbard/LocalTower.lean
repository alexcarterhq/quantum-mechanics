module

public import QM.Hubbard.TowerNorm
import Mathlib.Tactic.Module

/-!
# Local action on the η tower

Attach the staggered phase to each creation operator and its conjugate
to the corresponding annihilator. On the vacuum tower the local spin
occupancies coincide with the double-occupation projection. Removing
one pair at a specified site leaves a tower of one lower degree
projected onto configurations with this site empty.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {χ : ι → ℂ}

def weightedCreate (χ : ι → ℂ) (p : ι) : Observable ι := χ p • pairCreate p
def weightedRemove (χ : ι → ℂ) (p : ι) : Observable ι := conj (χ p) • pairRemove p

theorem weighted_adjoint (χ : ι → ℂ) (p : ι) :
    star (weightedCreate χ p) = weightedRemove χ p := by
  rw [weightedCreate, weightedRemove, star_smul, Complex.star_def, pairRemove]

theorem weighted_pairing (χ : ι → ℂ) (p : ι) (x y : State ι) :
    ⟪weightedCreate χ p x, y⟫_ℂ = ⟪x, weightedRemove χ p y⟫_ℂ := by
  rw [← weighted_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem create_eta (χ : ι → ℂ) (p : ι) : Commute (etaPlus χ) (weightedCreate χ p) := by
  apply commute_scale
  exact (Commute.sum_right _ _ _ fun q _ => commute_scale (pairs_commute p q) (χ q)).symm

theorem weighted_exchange (χ : ι → ℂ) {p q : ι} (hpq : p ≠ q) :
    Commute (weightedRemove χ p) (weightedCreate χ q) := by
  have h := bracket_eq_zero.mp ((remove_create p q).trans (ite_eq_right hpq))
  exact commute_scale (commute_scale h.symm _).symm _

theorem weighted_remove_eta (hu : UnitWeights χ) (p : ι) :
    bracket (weightedRemove χ p) (etaPlus χ) = 1 - charge p := by
  rw [weightedRemove, bracket_scale_left, remove_eta]
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, smul_apply, smul_smul, Complex.conj_mul', hu p, Complex.ofReal_one,
    one_pow, one_smul]

private theorem local_bracket (χ : ι → ℂ) (p : ι) (A : Observable ι)
    (ha : ∀ q, bracket A (pairCreate q) = if p = q then pairCreate q else 0) :
    bracket A (etaPlus χ) = weightedCreate χ p := by
  rw [etaPlus, bracket_sum_right, Finset.sum_eq_single p]
  · rw [bracket_scale_right, ha, ite_eq_left rfl, weightedCreate]
  · intro q _ hq
    rw [bracket_scale_right, ha, ite_eq_right (Ne.symm hq), scale_zero]
  · simp

theorem doublon_eta (χ : ι → ℂ) (p : ι) :
    bracket (doublon p) (etaPlus χ) = weightedCreate χ p :=
  local_bracket χ p _ (doublon_pair p)

theorem up_tower (χ : ι → ℂ) (p : ι) (n : ℕ) :
    occupation (up p) (tower χ n) = doublon p (tower χ n) := by
  induction n with
  | zero => simp [vacuum, occupation_ket, doublon_ket]
  | succ n ih =>
    rw [tower_succ, bracket_apply, bracket_apply (doublon p), ih,
      local_bracket χ p _ (up_pair p), doublon_eta]

theorem down_tower (χ : ι → ℂ) (p : ι) (n : ℕ) :
    occupation (down p) (tower χ n) = doublon p (tower χ n) := by
  induction n with
  | zero => simp [vacuum, occupation_ket, doublon_ket]
  | succ n ih =>
    rw [tower_succ, bracket_apply, bracket_apply (doublon p), ih,
      local_bracket χ p _ (down_pair p), doublon_eta]

theorem charge_tower (χ : ι → ℂ) (p : ι) (n : ℕ) :
    charge p (tower χ n) = doublon p (tower χ n) + doublon p (tower χ n) := by
  rw [charge, add_apply, up_tower, down_tower]

theorem doublon_tower (χ : ι → ℂ) (p : ι) (n : ℕ) :
    doublon p (tower χ (n+1)) = ((n : ℂ) + 1) • weightedCreate χ p (tower χ n) := by
  induction n with
  | zero =>
    rw [tower_succ, bracket_apply, doublon_eta, tower_zero]
    simp [vacuum, doublon_ket]
  | succ n ih =>
    have he := congrArg (fun A : Observable ι => A (tower χ n)) (create_eta χ p).eq
    change etaPlus χ (weightedCreate χ p (tower χ n)) =
      weightedCreate χ p (etaPlus χ (tower χ n)) at he
    rw [tower_succ χ (n+1), bracket_apply, doublon_eta, ih, map_smul, he,
      ← tower_succ, Nat.cast_succ]
    module

theorem remove_tower (hu : UnitWeights χ) (p : ι) (n : ℕ) :
    weightedRemove χ p (tower χ (n+1)) =
      ((n : ℂ) + 1) • (tower χ n - doublon p (tower χ n)) := by
  induction n with
  | zero =>
    rw [tower_succ, bracket_apply, weighted_remove_eta hu, sub_apply, one_apply_eq_self,
      charge_tower, tower_zero]
    simp [weightedRemove, smul_apply]
    simp [vacuum, doublon_ket]
  | succ n ih =>
    have he : etaPlus χ (doublon p (tower χ n)) =
        doublon p (tower χ (n+1)) - weightedCreate χ p (tower χ n) := by
      rw [tower_succ, bracket_apply (doublon p), doublon_eta, add_sub_cancel_right]
    rw [tower_succ χ (n+1), bracket_apply, weighted_remove_eta hu, sub_apply,
      one_apply_eq_self, charge_tower, ih, map_smul, map_sub, he, ← tower_succ,
      doublon_tower, Nat.cast_succ]
    module

end QM.Hubbard
end
