module

public import QM.Boson.BeamSplitter
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two-photon Hong–Ou–Mandel interference

Start with exactly one indistinguishable boson in each incoming port.
For every angle θ = gt the coincidence weight is cos²(2θ). At π/4 the
two contributions to the coincidence amplitude cancel and the two
bunching outcomes each carry probability one half.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

namespace BeamSplitter

def bothLeft : Occupation Mode := up 0 (up 0 0)
def bothRight : Occupation Mode := up 1 (up 1 0)
def oneEach : Occupation Mode := up 0 (up 1 0)

theorem left_ne_pair : bothLeft ≠ oneEach := by
  intro h
  have he := congrFun h 0
  norm_num [bothLeft, oneEach, up, Pi.single_apply] at he

theorem left_ne_right : bothLeft ≠ bothRight := by
  intro h
  have he := congrFun h 0
  norm_num [bothLeft, bothRight, up, Pi.single_apply] at he

theorem pair_ne_right : oneEach ≠ bothRight := by
  intro h
  have he := congrFun h 0
  norm_num [oneEach, bothRight, up, Pi.single_apply] at he

/-- Expansion for two arbitrary (possibly equal) incident orbitals. -/
theorem pair_expansion (u v : Mode → ℂ) :
    (prepare [u, v] : Space Mode) =
      (u 0 * v 0 * root 2) • ket bothLeft +
      (u 0 * v 1 + u 1 * v 0) • ket oneEach +
      (u 1 * v 1 * root 2) • ket bothRight := by
  have h00 : cre (0 : Mode) (e (up 0 0)) = root 2 • e bothLeft := by
    rw [cre_e, up_self]
    rfl
  have h01 : cre (0 : Mode) (e (up 1 0)) = e oneEach := by
    rw [cre_e, up_other (by decide : (1 : Mode) ≠ 0)]
    simp [oneEach]
  have h10 : cre (1 : Mode) (e (up 0 0)) = e oneEach := by
    rw [cre_e, up_other (by decide : (0 : Mode) ≠ 1), up_up 1 0]
    simp [oneEach]
  have h11 : cre (1 : Mode) (e (up 1 0)) = root 2 • e bothRight := by
    rw [cre_e, up_self]
    rfl
  rw [prepare, prepare, prepare, creator_apply, creator_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [cre_vacuum, map_add, map_smul, h00, h01, h10, h11, Submodule.coe_add,
    Submodule.coe_smul, coe_e]
  module

theorem pair_input :
    (prepare [Pi.single (0 : Mode) 1, Pi.single 1 1] : Space Mode) = ket oneEach := by
  rw [pair_expansion]
  simp

def bunch (θ : ℝ) : ℂ := (Real.cos θ : ℂ) * Real.sin θ * root 2

/-- The opposite sign of the two bunched amplitudes fixes the output phase. -/
theorem pair_output (h : Hbar) (g t : ℝ) :
    evolve h g t (ket oneEach) =
      bunch (g * t) • ket bothLeft + (Real.cos (2 * (g * t)) : ℂ) • ket oneEach +
      (-bunch (g * t)) • ket bothRight := by
  have he := evolve_preparation h g t [Pi.single (0 : Mode) 1, Pi.single 1 1]
  rw [pair_input, List.map_cons, List.map_cons, List.map_nil, pair_expansion] at he
  rw [he, Real.cos_two_mul']
  simp [rotate, bunch, -Complex.ofReal_sin, -Complex.ofReal_cos]
  module

theorem bunch_norm_sq (θ : ℝ) : ‖bunch θ‖ ^ 2 = Real.sin (2 * θ) ^ 2 / 2 := by
  rw [bunch, norm_mul, mul_pow, root_norm_sq, norm_mul, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sin_two_mul]
  norm_num
  ring

theorem coincidence_amplitude (h : Hbar) (g t : ℝ) :
    evolve h g t (ket oneEach) oneEach = (Real.cos (2 * (g * t)) : ℂ) := by
  rw [pair_output]
  simp [left_ne_pair, Ne.symm pair_ne_right]

theorem coincidence_probability (h : Hbar) (g t : ℝ) :
    ‖evolve h g t (ket oneEach) oneEach‖ ^ 2 = Real.cos (2 * (g * t)) ^ 2 := by
  rw [coincidence_amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem bunching_left (h : Hbar) (g t : ℝ) :
    ‖evolve h g t (ket oneEach) bothLeft‖ ^ 2 = Real.sin (2 * (g * t)) ^ 2 / 2 := by
  rw [pair_output, ← bunch_norm_sq]
  simp [Ne.symm left_ne_pair, Ne.symm left_ne_right]

theorem bunching_right (h : Hbar) (g t : ℝ) :
    ‖evolve h g t (ket oneEach) bothRight‖ ^ 2 = Real.sin (2 * (g * t)) ^ 2 / 2 := by
  rw [pair_output, ← bunch_norm_sq]
  simp [left_ne_right, pair_ne_right]

/-- Exact cancellation of coincidences at a balanced splitter. -/
theorem hong_ou_mandel (h : Hbar) {g t : ℝ} (hθ : g * t = Real.pi / 4) :
    evolve h g t (ket oneEach) oneEach = 0 ∧
      ‖evolve h g t (ket oneEach) bothLeft‖ ^ 2 = 1 / 2 ∧
      ‖evolve h g t (ket oneEach) bothRight‖ ^ 2 = 1 / 2 := by
  rw [coincidence_amplitude, bunching_left, bunching_right, hθ,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

end BeamSplitter

end QM.Boson
end
