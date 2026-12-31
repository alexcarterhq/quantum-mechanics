module

public import QM.Hubbard.SpinUnits
public import QM.Hubbard.EtaAlgebra
import Mathlib.Tactic.Module

/-!
# Spin rotation generators and their conservation

In dimensionless units S⁺ changes a down-spin fermion to an
up-spin fermion at the same site. These three generators commute
with all spin-independent integral Hamiltonians considered here.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

section Definitions
variable (ι : Type*) [LinearOrder ι] [Fintype ι]

def spinPlus : Observable ι := spinUnit ι false true
def spinMinus : Observable ι := spinUnit ι true false

def spinZ : Observable ι :=
  ((1 : ℂ) / 2) • (spinUnit ι false false - spinUnit ι true true)

def spinSq : Observable ι := casimir (spinPlus ι) (spinMinus ι) (spinZ ι)

theorem spinPlus_star : star (spinPlus ι) = spinMinus ι :=
  spinUnit_star ι false true

theorem spinMinus_star : star (spinMinus ι) = spinPlus ι :=
  spinUnit_star ι true false

theorem spinZ_selfAdjoint : IsSelfAdjoint (spinZ ι) := by
  rw [isSelfAdjoint_iff, spinZ, star_smul, adjoint_sub, spinUnit_star, spinUnit_star]
  simp

theorem spin_ladder : bracket (spinPlus ι) (spinMinus ι) = spinZ ι + spinZ ι := by
  rw [spinPlus, spinMinus, spinUnit_bracket, ite_eq_left rfl, ite_eq_left rfl, spinZ]
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, sub_apply, smul_apply]
  module

theorem spinZ_plus : bracket (spinZ ι) (spinPlus ι) = spinPlus ι := by
  rw [spinZ, spinPlus, bracket_scale_left, bracket_sub_left,
    spinUnit_bracket, spinUnit_bracket]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ite_eq_left, Bool.false_eq_true, Bool.true_eq_false, ite_false,
    sub_zero, zero_sub, neg_apply, smul_apply, sub_apply]
  module

theorem spinZ_minus : bracket (spinZ ι) (spinMinus ι) = -spinMinus ι := by
  rw [← spinPlus_star, bracket_swap, ← (spinZ_selfAdjoint ι).star_eq,
    ← bracket_star, spinZ_plus]

end Definitions

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem spinZ_conserved {A : Observable ι} (h : ∀ σ τ, Commute (spinUnit ι σ τ) A) :
    Commute (spinZ ι) A :=
  (commute_scale ((h false false).symm.sub_right (h true true).symm) _).symm

theorem spinSq_conserved {A : Observable ι} (h : ∀ σ τ, Commute (spinUnit ι σ τ) A) :
    Commute (spinSq ι) A := by
  have hp : Commute A (spinPlus ι) := (h false true).symm
  have hm : Commute A (spinMinus ι) := (h true false).symm
  have hz := (spinZ_conserved h).symm
  have hpm := (hp.mul_right hm).add_right (hm.mul_right hp)
  exact ((commute_scale hpm ((1 : ℂ)/2)).add_right (hz.mul_right hz)).symm

theorem electronic_spin (A : Matrix ι ι ℂ) (V : Integral ι) :
    Commute (spinPlus ι) (electronic A V) ∧ Commute (spinMinus ι) (electronic A V) ∧
    Commute (spinZ ι) (electronic A V) ∧ Commute (spinSq ι) (electronic A V) := by
  have h (σ τ : Bool) := spinUnit_electronic σ τ A V
  exact ⟨h false true, h true false, spinZ_conserved h, spinSq_conserved h⟩

theorem grand_spin (G : Bonds ι) (t : Couplings ι) (U μ : ℝ) :
    Commute (spinPlus ι) (grand G t U μ) ∧ Commute (spinMinus ι) (grand G t U μ) ∧
    Commute (spinZ ι) (grand G t U μ) ∧ Commute (spinSq ι) (grand G t U μ) := by
  have h (σ τ : Bool) := spinUnit_grand σ τ G t U μ
  exact ⟨h false true, h true false, spinZ_conserved h, spinSq_conserved h⟩

theorem spinUnit_pair (σ τ : Bool) (p : ι) :
    bracket (spinUnit ι σ τ) (pairCreate p) = if σ = τ then pairCreate p else 0 := by
  rw [pairCreate, up, down, bracket_mul_right, spinUnit_create, spinUnit_create]
  cases σ <;> cases τ <;> simp [create_square]

theorem spinUnit_eta (σ τ : Bool) (χ : ι → ℂ) :
    bracket (spinUnit ι σ τ) (etaPlus χ) = if σ = τ then etaPlus χ else 0 := by
  rw [etaPlus, bracket_sum_right]
  by_cases h : σ = τ <;> simp [bracket_scale_right, spinUnit_pair, h, scale_zero]

end QM.Hubbard
end
