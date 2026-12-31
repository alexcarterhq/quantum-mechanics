module

public import QM.Hubbard.DimerSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Exact singlet–triplet exchange and its strong-repulsion expansion -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (gap gap_nonneg gap_sq level)

/-- Zero triplet energy minus the lower singlet energy. -/
def exchange (t U : ℝ) : ℝ := (gap t U - U) / 2

theorem exchange_eq (t U : ℝ) : exchange t U * (U + exchange t U) = 4 * t ^ 2 := by
  rw [exchange]
  linear_combination (gap_sq t U) / 4

theorem levels (t U E : ℝ) :
    TwoEnergy t U E ↔ E = 0 ∨ E = U ∨ E = U + exchange t U ∨ E = -exchange t U := by
  rw [two_energy_iff, exchange, level, level]
  ring_nf

theorem exchange_nonneg (t U : ℝ) : 0 ≤ exchange t U := by
  rw [exchange]
  nlinarith [gap_nonneg t U, gap_sq t U, sq_nonneg t]

theorem upper_nonneg (t U : ℝ) : 0 ≤ U + exchange t U := by
  rw [exchange]
  nlinarith [gap_nonneg t U, gap_sq t U, sq_nonneg t]

theorem exchange_pos {t : ℝ} (ht : t ≠ 0) (U : ℝ) : 0 < exchange t U := by
  refine lt_of_le_of_ne (exchange_nonneg _ _) ?_
  intro h
  have he := exchange_eq t U
  rw [← h, zero_mul] at he
  nlinarith [sq_pos_of_ne_zero ht]

theorem upper_pos {t : ℝ} (ht : t ≠ 0) (U : ℝ) : 0 < U + exchange t U := by
  refine lt_of_le_of_ne (upper_nonneg _ _) ?_
  intro h
  have he := exchange_eq t U
  rw [← h, mul_zero] at he
  nlinarith [sq_pos_of_ne_zero ht]

theorem ground_energy (t U : ℝ) : IsLeast {E : ℝ | TwoEnergy t U E} (-exchange t U) := by
  refine ⟨(levels _ _ _).mpr (by simp), ?_⟩
  intro E h
  rcases (levels t U E).mp h with hE | hE | hE | hE <;>
    linarith [exchange_nonneg t U, upper_nonneg t U]

theorem first_excited (t : ℝ) {U : ℝ} (hu : 0 < U) (ht : t ≠ 0) :
    IsLeast {E : ℝ | TwoEnergy t U E ∧ -exchange t U < E} 0 := by
  refine ⟨⟨zero_energy _ _, neg_lt_zero.mpr (exchange_pos ht U)⟩, ?_⟩
  rintro E ⟨he,hg⟩
  rcases (levels t U E).mp he with hE | hE | hE | hE <;>
    linarith [exchange_pos ht U]

theorem exchange_remainder (t : ℝ) {U : ℝ} (hu : U ≠ 0) :
    4 * t ^ 2 / U - exchange t U = exchange t U ^ 2 / U := by
  rw [← exchange_eq t U]
  field_simp
  ring

theorem exchange_upper (t : ℝ) {U : ℝ} (hu : 0 < U) : exchange t U ≤ 4*t^2/U := by
  rw [← sub_nonneg, exchange_remainder t hu.ne']
  positivity

/-- A uniform, nonasymptotic error certificate for the effective exchange. -/
theorem exchange_approximation (t : ℝ) {U : ℝ} (hu : 0 < U) :
    0 ≤ 4 * t ^ 2 / U - exchange t U ∧
      4 * t ^ 2 / U - exchange t U ≤ 16 * t ^ 4 / U ^ 3 := by
  rw [exchange_remainder t hu.ne']
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (4 * t ^ 2 / U) ^ 2 / U :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (exchange_nonneg _ _)
        (exchange_upper t hu) 2) hu.le
    _ = _ := by ring

theorem exchange_strict {t U : ℝ} (ht : t ≠ 0) (hu : 0 < U) :
    exchange t U < 4 * t ^ 2 / U := by
  rw [← sub_pos, exchange_remainder t hu.ne']
  exact div_pos (sq_pos_of_pos (exchange_pos ht U)) hu

end Dimer

end QM.Hubbard
end
