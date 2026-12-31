module

public import QM.Hubbard.DimerEffective
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Exact error of the spin model at the matched exchange coefficient

The discarded singlet component is the projection onto the upper
hybridized energy. Its squared norm is the ground-state pair weight.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (gap)

def highPart (t U : ℝ) : Vec :=
  (gap t U : ℂ)⁻¹ • evenOdd (exchange t U) (-2 * (t : ℂ)) 0

theorem highPart_eigen (t U : ℝ) :
    H t U (highPart t U) = ((U + exchange t U : ℝ) : ℂ) • highPart t U := by
  have h : (exchange t U : ℂ) * ((U : ℂ) + exchange t U) = 4 * (t : ℂ)^2 := by
    exact_mod_cast exchange_eq t U
  rw [highPart, map_smul, smul_comm ((U + exchange t U : ℝ) : ℂ)]
  apply congrArg (_ • ·)
  rw [singlet_equations, Complex.ofReal_add]
  refine ⟨?_, by ring, by simp⟩
  linear_combination -h

theorem highPart_eq (t U : ℝ) (hg : gap t U ≠ 0) :
    (gap t U : ℂ) • highPart t U =
      (exchange t U : ℂ) • singlet + (-2 * (t : ℂ)) • plus := by
  rw [highPart, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hg), one_smul,
    evenOdd, zero_smul, add_zero]

theorem lowPart_eigen (t U : ℝ) (hg : gap t U ≠ 0) :
    H t U (singlet - highPart t U) = ((-exchange t U : ℝ) : ℂ) • (singlet - highPart t U) := by
  have he := highPart_eq t U hg
  rw [gap_split, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at he
  rw [map_sub, H_singlet, highPart_eigen, Complex.ofReal_neg, Complex.ofReal_add,
    eq_sub_of_add_eq' he.symm]
  module

theorem highPart_norm_sq (t U : ℝ) :
    ‖highPart t U‖ ^ 2 = exchange t U / gap t U := by
  rw [highPart, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
    sq_abs, evenOdd_norm, norm_mul, mul_pow, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero]
  have he : exchange t U ^ 2 + 2 ^ 2 * t ^ 2 + (0:ℝ)^2 = exchange t U * gap t U := by
    rw [gap_split]
    linear_combination -(exchange_eq t U)
  rw [he]
  by_cases hg : gap t U = 0
  · simp [hg]
  field_simp

theorem split_flow_difference (h : Hbar) (t U s : ℝ) (hg : gap t U ≠ 0) :
    Bounded.evolve h (H t U) s singlet - Spectral.phase h (-exchange t U) s • singlet =
      (Spectral.phase h (U + exchange t U) s - Spectral.phase h (-exchange t U) s) •
        highPart t U := by
  have hm := stationary_phase h (lowPart_eigen t U hg) s
  rw [map_sub, stationary_phase h (highPart_eigen t U) s, smul_sub] at hm
  rw [eq_add_of_sub_eq hm, sub_smul]
  abel

theorem matched_error (h : Hbar) (t U s : ℝ) (hg : gap t U ≠ 0) (v : Bell.Space) :
    Bounded.evolve h (H t U) s (register v) -
      Bounded.evolve h (effective (exchange t U)) s (register v) =
        overlap v • (Spectral.phase h (U + exchange t U) s -
          Spectral.phase h (-exchange t U) s) • highPart t U := by
  rw [effective_error_identity, split_flow_difference h t U s hg]

theorem matched_error_sq (h : Hbar) (t U s : ℝ) (hg : gap t U ≠ 0) (v : Bell.Space) :
    ‖Bounded.evolve h (H t U) s (register v) -
      Bounded.evolve h (effective (exchange t U)) s (register v)‖ ^ 2 =
        ‖overlap v‖ ^ 2 * (‖Spectral.phase h (U + exchange t U) s -
          Spectral.phase h (-exchange t U) s‖ ^ 2 * (exchange t U / gap t U)) := by
  rw [matched_error h t U s hg, norm_smul, norm_smul, mul_pow, mul_pow, highPart_norm_sq]

end Dimer

end QM.Hubbard
end
