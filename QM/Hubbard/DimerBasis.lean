module

public import QM.Hubbard.Dimer
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Orthonormality and coefficient uniqueness in the half-filled dimer -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

theorem inner_e (i : Fin 6) (x : Vec) : ⟪e i, x⟫_ℂ = x (cfg i) := by
  rw [e, ket, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem e_apply (i j : Fin 6) : e i (cfg j) = if i = j then 1 else 0 := by
  simp only [e, ket_apply, cfg_injective.eq_iff, eq_comm]

theorem state_at (x y z r s u : ℂ) (i : Fin 6) :
    state x y z r s u (cfg i) =
      ![b * (y+z), b * (y-z), b * (x+r), b * (r-x), s, u] i := by
  rw [expanded]
  fin_cases i <;> norm_num [PiLp.add_apply, PiLp.smul_apply, e_apply]

theorem state_inner (x y z r s u x' y' z' r' s' u' : ℂ) :
    ⟪state x y z r s u, state x' y' z' r' s' u'⟫_ℂ =
      conj x * x' + conj y * y' + conj z * z' + conj r * r' + conj s * s' + conj u * u' := by
  rw [expanded x y z r s u]
  simp only [inner_add_left, inner_smul_left, inner_e, state_at, map_mul, map_add, map_sub, conj_b]
  simp
  calc
    _ = (b*b) * (2 * (conj x*x' + conj y*y' + conj z*z' + conj r*r')) := by ring
    _ = _ := by rw [b_sq]; ring

theorem state_norm_sq (x y z r s u : ℂ) :
    ‖state x y z r s u‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖r‖ ^ 2 + ‖s‖ ^ 2 + ‖u‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), state_inner]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.add_re, Complex.ofReal_re]

theorem state_injective {x y z r s u x' y' z' r' s' u' : ℂ}
    (h : state x y z r s u = state x' y' z' r' s' u') :
    x = x' ∧ y = y' ∧ z = z' ∧ r = r' ∧ s = s' ∧ u = u' := by
  have he (a c d f g k : ℂ) :
      conj a * x + conj c * y + conj d * z + conj f * r + conj g * s + conj k * u =
      conj a * x' + conj c * y' + conj d * z' + conj f * r' + conj g * s' + conj k * u' := by
    rw [← state_inner, ← state_inner, h]
  exact ⟨by simpa using he 1 0 0 0 0 0, by simpa using he 0 1 0 0 0 0,
    by simpa using he 0 0 1 0 0 0, by simpa using he 0 0 0 1 0 0,
    by simpa using he 0 0 0 0 1 0, by simpa using he 0 0 0 0 0 1⟩

theorem state_smul (a x y z r s u : ℂ) :
    a • state x y z r s u = state (a*x) (a*y) (a*z) (a*r) (a*s) (a*u) := by
  simp only [state, evenOdd, triplets, smul_add, smul_smul]

theorem evenOdd_state (x y z : ℂ) : state x y z 0 0 0 = evenOdd x y z := by
  simp [state, triplets]

theorem triplets_state (r s u : ℂ) : state 0 0 0 r s u = triplets r s u := by
  simp [state, evenOdd]

theorem evenOdd_sector (x y z : ℂ) : evenOdd x y z ∈ twoSpace :=
  evenOdd_state x y z ▸ state_sector x y z 0 0 0

theorem triplets_sector (r s u : ℂ) : triplets r s u ∈ twoSpace :=
  triplets_state r s u ▸ state_sector 0 0 0 r s u

theorem evenOdd_inner (x y z x' y' z' : ℂ) :
    ⟪evenOdd x y z, evenOdd x' y' z'⟫_ℂ = conj x*x' + conj y*y' + conj z*z' := by
  rw [← evenOdd_state, ← evenOdd_state x', state_inner]
  simp

theorem evenOdd_norm (x y z : ℂ) : ‖evenOdd x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← evenOdd_state, state_norm_sq]
  simp

theorem triplets_inner (r s u r' s' u' : ℂ) :
    ⟪triplets r s u, triplets r' s' u'⟫_ℂ = conj r*r' + conj s*s' + conj u*u' := by
  rw [← triplets_state, ← triplets_state r', state_inner]
  simp

theorem orthogonal (x y z r s u : ℂ) :
    ⟪evenOdd x y z, triplets r s u⟫_ℂ = 0 := by
  rw [← evenOdd_state, ← triplets_state, state_inner]
  simp

end Dimer

end QM.Hubbard
end
