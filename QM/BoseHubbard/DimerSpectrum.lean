module

public import QM.BoseHubbard.DimerEigen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Exact set of energy levels with two particles in the dimer -/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

theorem state_injective {x y z r s u : ℂ} (he : state x y z = state r s u) :
    x = r ∧ y = s ∧ z = u := by
  have hf (a c d : ℂ) : conj a * x + conj c * y + conj d * z =
      conj a * r + conj c * s + conj d * u := by
    rw [← state_inner, ← state_inner, he]
  exact ⟨by simpa using hf 1 0 0, by simpa using hf 0 1 0, by simpa using hf 0 0 1⟩

theorem state_ne_zero {x y z : ℂ} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (state x y z : Space Mode) ≠ 0 := by
  intro h
  have hz : state x y z = state 0 0 0 := Subtype.ext (by simpa [state] using h)
  obtain ⟨rfl, rfl, rfl⟩ := state_injective hz
  simp at hne

/-- Point energy of the actual Fock Hamiltonian witnessed in the
two-particle number sector. -/
def TwoEnergy (J U E : ℝ) : Prop :=
  ∃ v : (hamiltonian (hopping J) (sites U)).domain, v.val ∈ sector Mode 2 ∧
    v.val ≠ 0 ∧ hamiltonian (hopping J) (sites U) v = (E : ℂ) • v.val

theorem energy_of_state {J U E : ℝ} {x y z : ℂ}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (he : energy J U (state x y z) = (E : ℂ) • state x y z) :
    TwoEnergy J U E :=
  ⟨⟨_, core_le _ _ (state x y z).property⟩, state_sector x y z, state_ne_zero hne,
    (energy_on_core J U _).trans (congrArg Subtype.val he)⟩

theorem odd_energy (J U : ℝ) : TwoEnergy J U U := by
  refine energy_of_state (x := 0) (y := 0) (z := 1) (by simp) ?_
  simp [state, energy_minus]

theorem even_energy (J U s : ℝ) (hs : s ^ 2 = U ^ 2 + 16 * J ^ 2) :
    TwoEnergy J U (level U s) := by
  by_cases he : s = U
  · rw [he, show level U U = U by rw [level]; ring]
    exact odd_energy J U
  refine energy_of_state ?_ (raw_eigen J U s hs 1 0)
  left
  simpa using sub_ne_zero.mpr (show (s : ℂ) ≠ U from Complex.ofReal_injective.ne he)

private theorem root_condition {J U E : ℝ} {x y z : ℂ}
    (hne : (state x y z : Space Mode) ≠ 0)
    (he : energy J U (state x y z) = (E : ℂ) • state x y z) :
    E = U ∨ E ^ 2 - U * E - 4 * J ^ 2 = 0 := by
  rw [energy_state, state_smul] at he
  obtain ⟨h₁, h₂, h₃⟩ := state_injective he
  have hx : ((E : ℂ) ^ 2 - U * E - 4 * J ^ 2) * x = 0 := by
    linear_combination -((E : ℂ) - U) * h₁ + 2 * (J : ℂ) * h₂
  have hy : ((E : ℂ) ^ 2 - U * E - 4 * J ^ 2) * y = 0 := by
    linear_combination 2 * (J : ℂ) * h₁ - (E : ℂ) * h₂
  by_cases hd : (E : ℂ) ^ 2 - U * E - 4 * J ^ 2 = 0
  · right
    exact_mod_cast hd
  have hz : z ≠ 0 := by
    intro hz
    apply hne
    simp [state, (mul_eq_zero.mp hx).resolve_left hd, (mul_eq_zero.mp hy).resolve_left hd, hz]
  exact Or.inl (Complex.ofReal_injective (mul_right_cancel₀ hz h₃).symm)

theorem two_energy_iff (J U E : ℝ) :
    TwoEnergy J U E ↔
      E = U ∨ E = level U (gap J U) ∨ E = level U (-gap J U) := by
  constructor
  · rintro ⟨v, hv, hn, he⟩
    let w := state (v.val oneEach) (b * (v.val bothLeft + v.val bothRight))
      (b * (v.val bothLeft - v.val bothRight))
    have hw : w.val = v.val := (sector_state hv).symm
    have hmat : energy J U w = (E : ℂ) • w := by
      let a : (hamiltonian (hopping J) (sites U)).domain := ⟨w.val, core_le _ _ w.property⟩
      have ha : a = v := Subtype.ext hw
      apply Subtype.ext
      calc
        (energy J U w : Space Mode) = hamiltonian (hopping J) (sites U) a :=
          (energy_on_core J U w).symm
        _ = (E : ℂ) • v.val := by rw [ha, he]
        _ = _ := by rw [Submodule.coe_smul, hw]
    have hnw : w.val ≠ 0 := by rw [hw]; exact hn
    rcases root_condition hnw hmat with h | h
    · exact Or.inl h
    have hp : (E - level U (gap J U)) * (E - level U (-gap J U)) = 0 := by
      rw [level, level]
      linear_combination h - (gap_sq J U) / 4
    exact Or.inr ((mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp)
  rintro (rfl | rfl | rfl)
  · exact odd_energy J _
  · exact even_energy _ _ _ (gap_sq J U)
  exact even_energy _ _ _ (by rw [neg_sq, gap_sq])

end Dimer

end QM.BoseHubbard
end
