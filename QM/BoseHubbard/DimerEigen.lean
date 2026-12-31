module

public import QM.BoseHubbard.DimerAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two dressed levels of the even dimer sector -/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

def gap (J U : ℝ) : ℝ := Real.sqrt (U ^ 2 + 16 * J ^ 2)

theorem gap_sq (J U : ℝ) : gap J U ^ 2 = U ^ 2 + 16 * J ^ 2 := by
  exact Real.sq_sqrt (by positivity)

theorem gap_nonneg (J U : ℝ) : 0 ≤ gap J U := Real.sqrt_nonneg _

theorem gap_zero (J U : ℝ) : gap J U = 0 ↔ J = 0 ∧ U = 0 := by
  constructor
  · intro h
    have he := gap_sq J U
    rw [h] at he
    exact ⟨by nlinarith [sq_nonneg U], by nlinarith [sq_nonneg J]⟩
  rintro ⟨rfl, rfl⟩
  simp [gap]

def level (U s : ℝ) : ℝ := (U + s) / 2

/-- A signed gap s selects the eigenvalue (U+s)/2. -/
def raw (J U s : ℝ) (x y : ℂ) : core Mode :=
  state ((s - U) * x - 4 * J * y) ((s + U) * y - 4 * J * x) 0

theorem raw_eigen (J U s : ℝ) (hs : s ^ 2 = U ^ 2 + 16 * J ^ 2) (x y : ℂ) :
    energy J U (raw J U s x y) = (level U s : ℂ) • raw J U s x y := by
  have hc : (s : ℂ) ^ 2 = (U : ℂ) ^ 2 + 16 * (J : ℂ) ^ 2 := by exact_mod_cast hs
  rw [raw, energy_state, state_smul, level]
  push_cast
  congr 1
  · linear_combination -(x / 2) * hc
  · linear_combination -(y / 2) * hc
  · simp

/-- Spectral component of the even part. At gap zero both summands
are half the input and the degenerate eigenvalue is zero. -/
def branch (J U s : ℝ) (x y : ℂ) : core Mode :=
  state (((1 - (U : ℂ) / s) * x - 4 * J / s * y) / 2)
    (((1 + (U : ℂ) / s) * y - 4 * J / s * x) / 2) 0

theorem branch_eq (J U s : ℝ) (hs : s ≠ 0) (x y : ℂ) :
    branch J U s x y = (2 * (s : ℂ))⁻¹ • raw J U s x y := by
  have hc := Complex.ofReal_ne_zero.mpr hs
  rw [branch, raw, state_smul]
  congr 1
  · field_simp
  · field_simp
  · simp

theorem branch_eigen (J U s : ℝ) (hs : s ^ 2 = U ^ 2 + 16 * J ^ 2) (x y : ℂ) :
    energy J U (branch J U s x y) = (level U s : ℂ) • branch J U s x y := by
  by_cases hz : s = 0
  · subst s
    have he : gap J U = 0 := by rw [gap, ← hs]; simp
    obtain ⟨rfl, rfl⟩ := (gap_zero J U).mp he
    rw [branch, energy_state, state_smul]
    simp [level]
  rw [branch_eq J U s hz, map_smul, raw_eigen J U s hs, smul_comm]

theorem branch_sum (J U s : ℝ) (x y : ℂ) :
    branch J U s x y + branch J U (-s) x y = state x y 0 := by
  rw [branch, branch, state_add]
  simp only [Complex.ofReal_neg, div_neg, zero_add]
  congr 1 <;> ring

theorem eigenspace_decomposition (J U : ℝ) (x y z : ℂ) :
    state x y z = branch J U (gap J U) x y + branch J U (-gap J U) x y + z • minus := by
  rw [branch_sum]
  simp [state]

theorem flow_branch (h : Hbar) (J U s : ℝ) (hs : s ^ 2 = U ^ 2 + 16 * J ^ 2)
    (t : ℝ) (x y : ℂ) :
    flow h J U t (branch J U s x y : Space Mode) =
      Spectral.phase h (level U s) t • (branch J U s x y : Space Mode) :=
  flow_eigenvector h J U _ _ (branch_eigen J U s hs x y) t

theorem flow_spectral (h : Hbar) (J U t : ℝ) (x y z : ℂ) :
    flow h J U t (state x y z : Space Mode) =
      Spectral.phase h (level U (gap J U)) t • (branch J U (gap J U) x y : Space Mode) +
      Spectral.phase h (level U (-gap J U)) t • (branch J U (-gap J U) x y : Space Mode) +
      z • Spectral.phase h U t • minus.val := by
  rw [eigenspace_decomposition J U, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
    map_add, map_add, map_smul, flow_branch h J U _ (gap_sq J U),
    flow_branch h J U _ (by rw [neg_sq, gap_sq]), flow_minus]

end Dimer

end QM.BoseHubbard
end
