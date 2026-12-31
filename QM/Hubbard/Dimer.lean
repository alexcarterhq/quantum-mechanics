module

public import QM.Hubbard.QuantumNumbers
public import QM.BoseHubbard.Dimer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Two-site Fermi–Hubbard system at half filling

The six two-fermion configurations are ordered as left pair, right
pair, up-down, down-up, up-up and down-down. The two opposite-spin
configurations have a relative minus sign in the spin singlet.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

abbrev Site := Fin 2
abbrev Orb := Mode Site
abbrev Vec := State Site

def H (t U : ℝ) : Observable Site := hamiltonian {(0,1)} (fun _ => t) U

theorem hermitian (t U : ℝ) : IsSelfAdjoint (H t U) := selfAdjoint _ _ _

def cfg : Fin 6 → Finset Orb :=
  ![{up 0, down 0}, {up 1, down 1}, {up 0, down 1},
    {down 0, up 1}, {up 0, up 1}, {down 0, down 1}]

def e (i : Fin 6) : Vec := ket (cfg i)

theorem cfg_card (i : Fin 6) : (cfg i).card = 2 := by
  fin_cases i <;> decide

theorem cfg_injective : Function.Injective cfg := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem e_orthonormal : Orthonormal ℂ e := ket_orthonormal.comp _ cfg_injective

theorem e_inner (i j : Fin 6) :
    ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp e_orthonormal i j

theorem card_orb : Fintype.card Orb = 4 := by
  rw [Fintype.card_congr (ofLex : Orb ≃ Site × Bool), Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]

def two : Count Orb := ⟨2, by rw [card_orb]; decide⟩
abbrev twoSpace := sectorSpace two

theorem e_sector (i : Fin 6) : e i ∈ twoSpace := by
  rw [twoSpace, mem_sectorSpace, e, sector_ket,
    ite_eq_left (show count (cfg i) = two from Fin.ext (cfg_card i))]

theorem span_two : Submodule.span ℂ (Set.range e) = twoSpace := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro x hx
    exact (Submodule.span_le.mpr (show Set.range e ⊆ twoSpace from by
      rintro _ ⟨i, rfl⟩
      exact e_sector i)) hx
  rw [finrank_span_eq_card e_orthonormal.linearIndependent, Fintype.card_fin, twoSpace,
    sector_dimension]
  change Nat.choose (Fintype.card Orb) 2 ≤ 6
  rw [card_orb]
  decide

def singlet : Vec := b • (e 2 - e 3)
def plus : Vec := b • (e 0 + e 1)
def minus : Vec := b • (e 0 - e 1)
def triplet : Vec := b • (e 2 + e 3)

def evenOdd (x y z : ℂ) : Vec := x • singlet + y • plus + z • minus
def triplets (r s u : ℂ) : Vec := r • triplet + s • e 4 + u • e 5
def state (x y z r s u : ℂ) : Vec := evenOdd x y z + triplets r s u

theorem expanded (x y z r s u : ℂ) :
    state x y z r s u =
      (b * (y+z)) • e 0 + (b * (y-z)) • e 1 + (b * (x+r)) • e 2 +
      (b * (r-x)) • e 3 + s • e 4 + u • e 5 := by
  rw [state, evenOdd, triplets, singlet, plus, minus, triplet]
  module

theorem state_sector (x y z r s u : ℂ) : state x y z r s u ∈ twoSpace := by
  rw [expanded]
  repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem | apply e_sector

theorem sector_state {v : Vec} (hv : v ∈ twoSpace) :
    ∃ x y z r s u, v = state x y z r s u := by
  rw [← span_two, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  refine ⟨b * (c 2 - c 3), b * (c 0 + c 1), b * (c 0 - c 1),
    b * (c 2 + c 3), c 4, c 5, ?_⟩
  rw [expanded]
  have h (a d : ℂ) : b * (b * (a+d) + b * (a-d)) = a := by
    rw [← mul_add, ← mul_assoc, b_sq]
    ring
  have g (a d : ℂ) : b * (b * (a+d) - b * (a-d)) = d := by
    rw [← mul_sub, ← mul_assoc, b_sq]
    ring
  rw [h, g, add_comm (b * (c 2 - c 3)), h, g, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp
  module

end Dimer

end QM.Hubbard
end
