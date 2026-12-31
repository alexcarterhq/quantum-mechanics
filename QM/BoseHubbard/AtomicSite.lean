module

public import QM.BoseHubbard.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Filling intervals of one decoupled Bose–Hubbard site

The chemical potential enters the grand Hamiltonian with sign −μ.
At n = 0 only a particle can be added. No inequality from a fictitious
state of occupation −1 is imposed.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Atomic

def site (u μ : ℝ) (n : ℕ) : ℝ :=
  u / 2 * ((n : ℝ) * (n - 1)) - μ * n

theorem difference (u μ : ℝ) (n : ℕ) :
    site u μ (n+1) - site u μ n = u * n - μ := by
  unfold site
  push_cast
  ring

/-- Closed interval, with an unbounded lower end at zero filling. -/
def Cell (u μ : ℝ) (n : ℕ) : Prop :=
  μ ≤ u * n ∧ (n = 0 ∨ u * ((n : ℝ) - 1) ≤ μ)

def Interior (u μ : ℝ) (n : ℕ) : Prop :=
  μ < u * n ∧ (n = 0 ∨ u * ((n : ℝ) - 1) < μ)

variable {u μ : ℝ} {n k : ℕ}

theorem Interior.cell (hi : Interior u μ n) : Cell u μ n :=
  ⟨hi.1.le, hi.2.imp_right le_of_lt⟩

@[simp] theorem vacuum_cell : Cell u μ 0 ↔ μ ≤ 0 := by simp [Cell]

@[simp] theorem vacuum_interior : Interior u μ 0 ↔ μ < 0 := by simp [Interior]

theorem successor_cell : Cell u μ (n+1) ↔ u * n ≤ μ ∧ μ ≤ u * (n+1 : ℝ) := by
  simp [Cell, and_comm]

theorem successor_interior :
    Interior u μ (n+1) ↔ u * n < μ ∧ μ < u * (n+1 : ℝ) := by
  simp [Interior, and_comm]

theorem cell_exists (hu : 0 < u) (μ : ℝ) : ∃ n, Cell u μ n := by
  have he : ∃ n : ℕ, μ ≤ u * n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (μ / u)
    exact ⟨n, (div_lt_iff₀' hu).mp hn |>.le⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  rcases h : Nat.find he with _ | n
  · exact Or.inl rfl
  right
  have hl := Nat.find_min he (show n < Nat.find he by omega)
  simpa using (lt_of_not_ge hl).le

theorem particle_cost (hu : 0 ≤ u) (hc : Cell u μ n) (hk : n < k) :
    site u μ n + (u * n - μ) ≤ site u μ k := by
  have he : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hf : 0 ≤ u / 2 * (k + n : ℝ) - μ := by
    nlinarith [hc.1, mul_nonneg hu (show 0 ≤ (k : ℝ) - n by linarith)]
  unfold site
  linarith only [mul_nonneg (show 0 ≤ (k : ℝ) - n - 1 by linarith) hf]

theorem hole_cost (hu : 0 ≤ u) (hc : Cell u μ n) (hk : k < n) :
    site u μ n + (μ - u * ((n : ℝ) - 1)) ≤ site u μ k := by
  have he : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hl := hc.2.resolve_left (by omega)
  have hf : 0 ≤ μ - u / 2 * (k + n - 2 : ℝ) := by
    nlinarith [mul_nonneg hu (show 0 ≤ (n : ℝ) - k by linarith)]
  unfold site
  linarith only [mul_nonneg (show 0 ≤ (n : ℝ) - k - 1 by linarith) hf]

theorem site_le (hu : 0 ≤ u) (hc : Cell u μ n) (k : ℕ) : site u μ n ≤ site u μ k := by
  rcases lt_trichotomy n k with h | rfl | h
  · exact (le_add_of_nonneg_right (sub_nonneg.mpr hc.1)).trans (particle_cost hu hc h)
  · exact le_rfl
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (hc.2.resolve_left (by omega)))).trans
    (hole_cost hu hc h)

theorem site_min_iff (hu : 0 ≤ u) :
    (∀ k, site u μ n ≤ site u μ k) ↔ Cell u μ n := by
  refine ⟨fun hm => ⟨?_, ?_⟩, site_le hu⟩
  · linarith [difference u μ n, hm (n+1)]
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    rw [Nat.cast_succ, add_sub_cancel_right]
    linarith [difference u μ k, hm k]

/-- Smaller of the addition and removal costs, or the sole addition
cost if the ground state is empty. -/
def excitation (u μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then -μ else min (u * n - μ) (μ - u * ((n : ℝ) - 1))

theorem excitation_pos (hi : Interior u μ n) : 0 < excitation u μ n := by
  by_cases hn : n = 0
  · subst n
    exact neg_pos.mpr (vacuum_interior.mp hi)
  rw [excitation, ite_eq_right hn]
  exact lt_min (sub_pos.mpr hi.1) (sub_pos.mpr (hi.2.resolve_left hn))

theorem site_gap (hu : 0 ≤ u) (hc : Cell u μ n) (hk : k ≠ n) :
    site u μ n + excitation u μ n ≤ site u μ k := by
  rcases lt_or_gt_of_ne hk with hl | hl
  · refine le_trans (add_le_add le_rfl ?_) (hole_cost hu hc hl)
    rw [excitation, ite_eq_right (by omega)]
    exact min_le_right _ _
  refine le_trans (add_le_add le_rfl ?_) (particle_cost hu hc hl)
  by_cases hn : n = 0
  · simp [excitation, hn]
  rw [excitation, ite_eq_right hn]
  exact min_le_left _ _

theorem excitation_attained (u μ : ℝ) (n : ℕ) :
    ∃ k, k ≠ n ∧ site u μ k = site u μ n + excitation u μ n := by
  cases n with
  | zero => exact ⟨1, by decide, by simp [site, excitation]⟩
  | succ n =>
    simp only [excitation, Nat.succ_ne_zero, ite_false, Nat.cast_succ, add_sub_cancel_right]
    rcases le_total (u * ((n : ℝ) + 1) - μ) (μ - u * n) with h | h
    · refine ⟨n+1+1, by omega, ?_⟩
      rw [min_eq_left h]
      have he := difference u μ (n+1)
      rw [Nat.cast_add_one] at he
      linarith
    refine ⟨n, by omega, ?_⟩
    rw [min_eq_right h]
    linarith [difference u μ n]

theorem boundary_cell (hu : 0 ≤ u) (n : ℕ) : Cell u (u * n) n :=
  ⟨le_rfl, Or.inr (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hu)⟩

theorem boundary_eq (hu : 0 < u) (n k : ℕ) :
    site u (u * n) k = site u (u * n) n ↔ k = n ∨ k = n + 1 := by
  have hf : site u (u * n) k - site u (u * n) n =
      (u / 2) * ((k : ℝ) - n) * (k - ((n : ℝ) + 1)) := by
    unfold site
    ring
  rw [← sub_eq_zero, hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [← Nat.cast_add_one]
  simp only [Nat.cast_inj, (show u / 2 ≠ 0 from (half_pos hu).ne'), false_or]

end Atomic

end QM.BoseHubbard
end
