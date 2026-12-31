module

public import QM.BoseHubbard.Dynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two bosons on two identical sites

The hopping energy is −J. In the two-particle sector, use the
orthonormal basis of the separated state and even and odd combinations
of doubly occupied states. Every coefficient is complex.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

def hopping (J : ℝ) : Matrix Mode Mode ℂ := !![0, -(J : ℂ); -(J : ℂ), 0]

theorem hermitian (J : ℝ) : (hopping J).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hopping, Matrix.conjTranspose_apply]

def sites (U : ℝ) : Mode → ℝ := fun _ => U

def energy (J U : ℝ) : CoreOp Mode := matrix (hopping J) (sites U)

def flow (h : Hbar) (J U t : ℝ) : Space Mode →L[ℂ] Space Mode :=
  BoseHubbard.evolve (hermitian J) (sites U) h t

def b : ℂ := root 2 / 2
def separated : core Mode := e oneEach
def plus : core Mode := b • (e bothLeft + e bothRight)
def minus : core Mode := b • (e bothLeft - e bothRight)

def state (x y z : ℂ) : core Mode := x • separated + y • plus + z • minus

@[simp] theorem conj_b : conj b = b := by simp [b, map_ofNat]

theorem root_two_sq : root 2 * root 2 = 2 := by simpa using root_sq 2

theorem b_sq : b * b = 1 / 2 := by
  rw [b, div_mul_div_comm, root_two_sq]
  norm_num

theorem b_norm_sq : ‖b‖ ^ 2 = 1 / 2 := by
  rw [b, norm_div, div_pow, root_norm_sq]
  norm_num

theorem root_mul_b : root 2 * b = 1 := by
  rw [b, ← mul_div_assoc, root_two_sq]
  norm_num

theorem expanded (x y z : ℂ) :
    (state x y z : Space Mode) = x • ket oneEach + (b * (y + z)) • ket bothLeft +
      (b * (y - z)) • ket bothRight := by
  simp only [state, separated, plus, minus, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, coe_e]
  module

@[simp] theorem state_separated (x y z : ℂ) : (state x y z : Space Mode) oneEach = x := by
  rw [expanded]
  simp [left_ne_pair, Ne.symm pair_ne_right]

@[simp] theorem state_left (x y z : ℂ) : (state x y z : Space Mode) bothLeft = b * (y + z) := by
  rw [expanded]
  simp [Ne.symm left_ne_pair, Ne.symm left_ne_right]

@[simp] theorem state_right (x y z : ℂ) : (state x y z : Space Mode) bothRight = b * (y - z) := by
  rw [expanded]
  simp [pair_ne_right, left_ne_right]

theorem state_support (x y z : ℂ) (n : Occupation Mode)
    (hc : oneEach ≠ n) (hl : bothLeft ≠ n) (hr : bothRight ≠ n) :
    (state x y z : Space Mode) n = 0 := by
  rw [expanded]
  simp [hc, hl, hr]

theorem state_inner (x y z r s u : ℂ) :
    ⟪(state x y z : Space Mode), (state r s u : Space Mode)⟫_ℂ =
      conj x * r + conj y * s + conj z * u := by
  rw [expanded x y z, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_ket_left, inner_ket_left, inner_ket_left, state_separated,
    state_left, state_right, map_mul, map_mul, conj_b, map_add, map_sub]
  calc
    _ = conj x * r + (b * b) * ((conj y + conj z) * (s + u)) +
      (b * b) * ((conj y - conj z) * (s - u)) := by ring
    _ = _ := by rw [b_sq]; ring

theorem state_norm_sq (x y z : ℂ) :
    ‖(state x y z : Space Mode)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), state_inner]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re]

theorem state_smul (c x y z : ℂ) : c • state x y z = state (c*x) (c*y) (c*z) := by
  simp only [state, smul_add, smul_smul]

theorem state_add (x y z r s u : ℂ) : state x y z + state r s u = state (x+r) (y+s) (z+u) := by
  simp only [state]
  module

theorem separated_state : (state 1 0 0 : Space Mode) = ket oneEach := by simp [expanded]

theorem left_state : (state 0 b b : Space Mode) = ket bothLeft := by
  rw [expanded, mul_add, b_sq]
  norm_num

theorem right_state : (state 0 b (-b) : Space Mode) = ket bothRight := by
  rw [expanded, add_neg_cancel, sub_neg_eq_add, mul_add, b_sq]
  norm_num

theorem grade_two (n : Occupation Mode) :
    grade n = 2 ↔ n = oneEach ∨ n = bothLeft ∨ n = bothRight := by
  rw [grade, Fin.sum_univ_two]
  constructor
  · intro hn
    have h : n 0 = 1 ∨ n 0 = 2 ∨ n 0 = 0 := by omega
    rcases h with h | h | h
    · left
      funext i
      fin_cases i <;> norm_num [oneEach, up, Pi.single_apply] <;> omega
    · right; left
      funext i
      fin_cases i <;> norm_num [bothLeft, up, Pi.single_apply] <;> omega
    right; right
    funext i
    fin_cases i <;> norm_num [bothRight, up, Pi.single_apply] <;> omega
  rintro (rfl | rfl | rfl) <;> norm_num [oneEach, bothLeft, bothRight, up, Pi.single_apply]

theorem state_sector (x y z : ℂ) : (state x y z : Space Mode) ∈ sector Mode 2 := by
  intro n hn
  rw [Ne, grade_two, not_or, not_or] at hn
  exact state_support x y z n (Ne.symm hn.1) (Ne.symm hn.2.1) (Ne.symm hn.2.2)

/-- Completeness of the three basis vectors in the entire two-boson sector. -/
theorem sector_state {v : Space Mode} (hv : v ∈ sector Mode 2) :
    v = (state (v oneEach) (b * (v bothLeft + v bothRight))
      (b * (v bothLeft - v bothRight)) : Space Mode) := by
  apply lp.ext
  funext n
  by_cases h : grade n = 2
  · rcases (grade_two _).mp h with rfl | rfl | rfl
    · rw [state_separated]
    · rw [state_left, ← mul_add, ← mul_assoc, b_sq]
      ring
    rw [state_right, ← mul_sub, ← mul_assoc, b_sq]
    ring
  rw [hv n h, state_sector _ _ _ n h]

end Dimer

end QM.BoseHubbard
end
