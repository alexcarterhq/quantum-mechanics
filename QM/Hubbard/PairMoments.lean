module

public import QM.Hubbard.LocalTower
import Mathlib.Tactic.Ring

/-!
# Recurrences for the one-site density, coincidence and pair coherence

We work with unnormalized vectors first. Pair phases are attached to
the operators, so the staggered two-point function has a real value
independent of the selected sites.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Moments

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {χ : ι → ℂ}

def mass (x : State ι) : ℂ := ⟪x,x⟫_ℂ
def density (p : ι) (x : State ι) : ℂ := ⟪x,doublon p x⟫_ℂ
def joint (p q : ι) (x : State ι) : ℂ := ⟪doublon p x,doublon q x⟫_ℂ
def coherence (χ : ι → ℂ) (p q : ι) (x : State ι) : ℂ :=
  ⟪weightedRemove χ p x,weightedRemove χ q x⟫_ℂ

theorem doublon_inner (p : ι) (x y : State ι) :
    ⟪doublon p x,y⟫_ℂ = ⟪x,doublon p y⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (doublon p) x y
  rw [← ContinuousLinearMap.star_eq_adjoint, (doublon_projection p).isSelfAdjoint.star_eq] at h
  exact h.symm

theorem create_inner (χ : ι → ℂ) (p q : ι) (hpq : p ≠ q) (x : State ι) :
    ⟪weightedCreate χ p x,weightedCreate χ q x⟫_ℂ = coherence χ q p x := by
  rw [weighted_pairing, ← mul_apply_eq_comp, (weighted_exchange χ hpq).eq,
    mul_apply_eq_comp, coherence, ← weighted_adjoint χ q,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem mass_step (hu : UnitWeights χ) (n : ℕ) :
    mass (tower χ (n+1)) =
      ((n : ℂ) + 1) * (Fintype.card ι - (n : ℂ)) * mass (tower χ n) := by
  have he := eta_pairing χ (tower χ n) (tower χ (n+1))
  rw [← tower_succ, lower_tower hu, inner_smul_right] at he
  exact he

theorem density_step (hu : UnitWeights χ) (p : ι) (n : ℕ) :
    density p (tower χ (n+1)) =
      ((n : ℂ) + 1) ^ 2 * (mass (tower χ n) - density p (tower χ n)) := by
  rw [density, doublon_tower, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    weighted_adjoint, remove_tower hu, inner_smul_left, map_add, map_natCast, map_one,
    inner_sub_left, doublon_inner, mass, density]
  ring

theorem joint_step (χ : ι → ℂ) {p q : ι} (hpq : p ≠ q) (n : ℕ) :
    joint p q (tower χ (n+1)) = ((n : ℂ) + 1) ^ 2 * coherence χ q p (tower χ n) := by
  rw [joint, doublon_tower, doublon_tower, inner_smul_left, inner_smul_right, map_add,
    map_natCast, map_one, create_inner χ p q hpq]
  ring

theorem coherence_step (hu : UnitWeights χ) (p q : ι) (n : ℕ) :
    coherence χ p q (tower χ (n+1)) = ((n : ℂ) + 1) ^ 2 *
      (mass (tower χ n) - density p (tower χ n) - density q (tower χ n) +
        joint p q (tower χ n)) := by
  rw [coherence, remove_tower hu, remove_tower hu, inner_smul_left, inner_smul_right,
    map_add, map_natCast, map_one, inner_sub_left, inner_sub_right, inner_sub_right,
    doublon_inner p _ (tower χ n), mass, density, density, joint]
  ring

end Moments

end QM.Hubbard
end
