module

public import QM.Hubbard.DimerAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Singlet and triplet classification by the actual spin Casimir -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

theorem spinUnit_empty (σ τ : Bool) :
    spinUnit Site σ τ (vacuum Orb) = 0 := by
  simp [spinUnit, transfer, mul_apply_eq_comp]

theorem spinUnit_wedge (σ τ α β : Bool) (p q : Site) :
    spinUnit Site σ τ (wedge (label p α) (label q β)) =
      (if τ = β then wedge (label p α) (label q σ) else 0) +
        if τ = α then wedge (label p σ) (label q β) else 0 := by
  rw [wedge_action (spinUnit_empty _ _), spinUnit_create, spinUnit_create]
  split_ifs <;> simp [wedge]

theorem spin_actions (i : Fin 6) :
    spinPlus Site (e i) = ![0,0,e 4,e 4,0,e 3 + e 2] i ∧
    spinMinus Site (e i) = ![0,0,e 5,e 5,e 2 + e 3,0] i ∧
    spinZ Site (e i) = ![0,0,0,0,e 4,-e 5] i := by
  fin_cases i <;>
    norm_num [spinPlus, spinMinus, spinZ, smul_apply, sub_apply,
      ← w0, ← w1, ← w2, ← w3, ← w4, ← w5, up, down, spinUnit_wedge, wedge_self]
  all_goals module

theorem spinRaise_e (i : Fin 6) :
    spinPlus Site (e i) = ![0,0,e 4,e 4,0,e 3 + e 2] i := (spin_actions i).1

theorem spinLower_e (i : Fin 6) :
    spinMinus Site (e i) = ![0,0,e 5,e 5,e 2 + e 3,0] i := (spin_actions i).2.1

theorem spinZ_e (i : Fin 6) :
    spinZ Site (e i) = ![0,0,0,0,e 4,-e 5] i := (spin_actions i).2.2

theorem spinSq_evenOdd (x y z : ℂ) : spinSq Site (evenOdd x y z) = 0 := by
  rw [spinSq, casimir, evenOdd, singlet, plus, minus]
  simp [add_apply, smul_apply, mul_apply_eq_comp, spinRaise_e, spinLower_e, spinZ_e]

theorem spinZ_evenOdd (x y z : ℂ) : spinZ Site (evenOdd x y z) = 0 := by
  simp [evenOdd, singlet, plus, minus, spinZ_e]

theorem spinZ_triplets (r s u : ℂ) :
    spinZ Site (triplets r s u) = s • e 4 - u • e 5 := by
  simp [triplets, triplet, spinZ_e, sub_eq_add_neg]

theorem spinSq_triplets (r s u : ℂ) :
    spinSq Site (triplets r s u) = (2 : ℂ) • triplets r s u := by
  rw [spinSq, casimir, add_apply, smul_apply, add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, triplets, triplet]
  simp [spinRaise_e, spinLower_e, spinZ_e]
  module

theorem spinSq_state (x y z r s u : ℂ) :
    spinSq Site (state x y z r s u) = (2 : ℂ) • triplets r s u := by
  rw [state, map_add, spinSq_evenOdd, spinSq_triplets, zero_add]

def IsSinglet (v : Vec) : Prop := v ∈ twoSpace ∧ spinSq Site v = 0
def IsTriplet (v : Vec) : Prop := v ∈ twoSpace ∧ spinSq Site v = (2 : ℂ) • v

theorem singlet_iff (v : Vec) :
    IsSinglet v ↔ ∃ x y z, v = evenOdd x y z := by
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨x,y,z,r,s,u,rfl⟩ := sector_state hv
    rw [spinSq_state, smul_eq_zero] at hs
    exact ⟨x,y,z, by rw [state, hs.resolve_left (by norm_num), add_zero]⟩
  rintro ⟨x,y,z,rfl⟩
  exact ⟨evenOdd_sector x y z, spinSq_evenOdd x y z⟩

theorem triplet_iff (v : Vec) :
    IsTriplet v ↔ ∃ r s u, v = triplets r s u := by
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨x,y,z,r,s,u,rfl⟩ := sector_state hv
    rw [spinSq_state] at hs
    exact ⟨r,s,u, ((smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)).mp hs).symm⟩
  rintro ⟨r,s,u,rfl⟩
  exact ⟨triplets_sector r s u, spinSq_triplets r s u⟩

theorem triplet_energy {v : Vec} (hv : IsTriplet v) (t U : ℝ) : H t U v = 0 := by
  obtain ⟨r,s,u,rfl⟩ := (triplet_iff v).mp hv
  exact H_triplets _ _ _ _ _

end Dimer

end QM.Hubbard
end
