module

public import QM.Hubbard.Spin
public import QM.Hubbard.TowerNorm
import Mathlib.Tactic.Module

/-!
# Spin and pseudospin of the η tower

All the normalized η states are spin singlets. They have the common
pseudospin Casimir eigenvalue (L/2)(L/2+1) and magnetic label n−L/2.
These claims concern the finite Fock vectors themselves.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {χ : ι → ℂ}

theorem casimir_selfAdjoint {M : Type*} [Fintype M] {P Q Z : Op M}
    (hp : star P = Q) (hq : star Q = P) (hz : IsSelfAdjoint Z) :
    IsSelfAdjoint (casimir P Q Z) := by
  rw [isSelfAdjoint_iff, casimir, adjoint_add, star_smul, adjoint_add, star_mul,
    star_mul, star_mul, hp, hq, hz.star_eq]
  simp

theorem spinSq_selfAdjoint (ι : Type*) [LinearOrder ι] [Fintype ι] :
    IsSelfAdjoint (spinSq ι) :=
  casimir_selfAdjoint (spinPlus_star ι) (spinMinus_star ι) (spinZ_selfAdjoint ι)

theorem etaSq_selfAdjoint (χ : ι → ℂ) : IsSelfAdjoint (etaSq χ) :=
  casimir_selfAdjoint rfl (star_star (etaPlus χ)) (etaZ_selfAdjoint ι)

theorem spinUnit_tower (σ τ : Bool) (χ : ι → ℂ) (n : ℕ) :
    spinUnit ι σ τ (tower χ n) = if σ = τ then (n : ℂ) • tower χ n else 0 := by
  induction n with
  | zero =>
    simp [spinUnit, _root_.sum_apply, transfer, mul_apply_eq_comp]
  | succ n ih =>
    rw [tower_succ, bracket_apply, spinUnit_eta, ih]
    by_cases h : σ = τ <;> simp [h, add_smul]

theorem spin_tower (χ : ι → ℂ) (n : ℕ) :
    spinPlus ι (tower χ n) = 0 ∧ spinMinus ι (tower χ n) = 0 ∧
    spinZ ι (tower χ n) = 0 := by
  simp [spinPlus, spinMinus, spinZ, spinUnit_tower, sub_apply, smul_apply]

theorem etaState_singlet (χ : ι → ℂ) (n : Count ι) :
    spinZ ι (etaState χ n) = 0 ∧ spinSq ι (etaState χ n) = 0 := by
  obtain ⟨hp, hm, hz⟩ := spin_tower χ n.val
  simp only [etaState, map_smul, spinSq, casimir, add_apply, smul_apply, mul_apply_eq_comp,
    hp, hm, hz, map_zero, smul_zero, add_zero, and_self]

theorem etaZ_tower (χ : ι → ℂ) (n : ℕ) :
    etaZ ι (tower χ n) =
      ((n : ℂ) - (Fintype.card ι : ℂ) / 2) • tower χ n := by
  rw [etaZ, smul_apply, sub_apply, number_tower, smul_apply, one_apply_eq_self]
  module

theorem raise_lower (hu : UnitWeights χ) (n : ℕ) :
    etaPlus χ (etaMinus χ (tower χ n)) =
      ((n : ℂ) * (Fintype.card ι - (n : ℂ) + 1)) • tower χ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [lower_tower hu, map_smul, ← tower_succ, Nat.cast_succ]
    module

theorem etaSq_tower (hu : UnitWeights χ) (n : ℕ) :
    etaSq χ (tower χ n) =
      ((Fintype.card ι : ℂ) / 2 * (Fintype.card ι / (2 : ℂ) + 1)) • tower χ n := by
  rw [etaSq, casimir, add_apply, smul_apply, add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, raise_lower hu, ← tower_succ, lower_tower hu,
    etaZ_tower, map_smul, etaZ_tower]
  module

theorem etaState_pseudospin (hu : UnitWeights χ) (n : Count ι) :
    etaZ ι (etaState χ n) =
      ((n.val : ℂ) - (Fintype.card ι : ℂ) / 2) • etaState χ n ∧
    etaSq χ (etaState χ n) =
      ((Fintype.card ι : ℂ) / 2 * (Fintype.card ι / (2 : ℂ) + 1)) • etaState χ n := by
  rw [etaState, map_smul, map_smul, etaSq_tower hu, etaZ_tower]
  exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩

end QM.Hubbard
end
