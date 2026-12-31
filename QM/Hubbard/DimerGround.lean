module

public import QM.Hubbard.DimerExchange
public import QM.Hubbard.DimerReadout
import Mathlib.Tactic.LinearCombination

/-! # Ground-state ray and exact double occupation at nonzero hopping -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (gap)

theorem gap_split (t U : ℝ) : gap t U = U + 2 * exchange t U := by
  rw [exchange]
  ring

theorem gap_pos {t : ℝ} (ht : t ≠ 0) (U : ℝ) : 0 < gap t U := by
  rw [gap_split]
  linarith [exchange_pos ht U, upper_pos ht U]

def groundVector (t U : ℝ) : Vec := evenOdd (2*t) (exchange t U) 0

theorem groundVector_singlet (t U : ℝ) : IsSinglet (groundVector t U) :=
  ⟨evenOdd_sector _ _ _, spinSq_evenOdd _ _ _⟩

theorem groundVector_energy (t U : ℝ) :
    H t U (groundVector t U) = ((-exchange t U : ℝ) : ℂ) • groundVector t U := by
  have h : (exchange t U : ℂ) * ((U : ℂ) + exchange t U) = 4 * (t : ℂ)^2 := by
    exact_mod_cast exchange_eq t U
  rw [groundVector, singlet_equations, Complex.ofReal_neg]
  refine ⟨by ring, ?_, by simp⟩
  linear_combination h

theorem groundVector_norm (t U : ℝ) :
    ‖groundVector t U‖ ^ 2 = exchange t U * gap t U := by
  rw [groundVector, evenOdd_norm, norm_mul, mul_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, gap_split]
  linear_combination -(exchange_eq t U)

theorem groundVector_ne_zero {t : ℝ} (ht : t ≠ 0) (U : ℝ) : groundVector t U ≠ 0 := by
  have h : 0 < ‖groundVector t U‖ ^ 2 := by
    rw [groundVector_norm]
    exact mul_pos (exchange_pos ht _) (gap_pos ht _)
  intro he
  simp [he] at h

theorem ground_ray {t : ℝ} (ht : t ≠ 0) (U : ℝ) {v : Vec} (hv : v ∈ twoSpace) :
    H t U v = ((-exchange t U : ℝ) : ℂ) • v ↔ ∃ c : ℂ, v = c • groundVector t U := by
  constructor
  · intro he
    have hs := nonzero_singlet hv he (neg_ne_zero.mpr (exchange_pos ht U).ne')
    obtain ⟨x,y,z,rfl⟩ := (singlet_iff _).mp hs
    rw [singlet_equations, Complex.ofReal_neg] at he
    obtain ⟨hx,_,hz⟩ := he
    have hc : ((U : ℂ) + exchange t U) ≠ 0 := by
      exact_mod_cast (upper_pos ht U).ne'
    have hz' : z = 0 := (mul_eq_zero.mp (show ((U : ℂ) + exchange t U)*z = 0 by
      linear_combination hz)).resolve_left hc
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    refine ⟨x/(2*t), ?_⟩
    rw [groundVector, ← evenOdd_state, ← evenOdd_state (2*t), state_smul, hz', mul_zero]
    congr 1
    · field_simp
    field_simp
    linear_combination -hx
  rintro ⟨c,rfl⟩
  rw [map_smul, groundVector_energy, smul_comm]

def ground (t U : ℝ) : Vec := (‖groundVector t U‖ : ℂ)⁻¹ • groundVector t U

theorem ground_norm {t : ℝ} (ht : t ≠ 0) (U : ℝ) : ‖ground t U‖ = 1 := by
  rw [ground, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (groundVector_ne_zero ht U))]

theorem ground_singlet (t U : ℝ) : IsSinglet (ground t U) := by
  rw [ground]
  exact ⟨twoSpace.smul_mem _ (groundVector_singlet t U).1,
    by rw [map_smul, (groundVector_singlet t U).2, smul_zero]⟩

theorem ground_eigenvector (t U : ℝ) :
    H t U (ground t U) = ((-exchange t U : ℝ) : ℂ) • ground t U := by
  rw [ground, map_smul, groundVector_energy, smul_comm]

theorem groundVector_doublon (t U : ℝ) (p : Site) :
    Projective.weight (doublon p) (groundVector t U) = (exchange t U)^2 / 2 := by
  rw [groundVector, ← evenOdd_state]
  fin_cases p <;> simp [left_weight, right_weight, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem ground_doublon {t : ℝ} (ht : t ≠ 0) (U : ℝ) (p : Site) :
    Projective.weight (doublon p) (ground t U) = exchange t U / (2 * gap t U) := by
  have hp := exchange_pos ht U
  have hg := gap_pos ht U
  rw [ground, Projective.weight, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, mul_pow, inv_pow, groundVector_norm]
  change _ * Projective.weight (doublon p) (groundVector t U) = _
  rw [groundVector_doublon]
  field_simp

theorem ground_pair_weight {t : ℝ} (ht : t ≠ 0) (U : ℝ) :
    Projective.weight (doublon 0) (ground t U) +
      Projective.weight (doublon 1) (ground t U) = exchange t U / gap t U := by
  rw [ground_doublon ht, ground_doublon ht]
  ring

theorem ground_pair_bound (t : ℝ) {U : ℝ} (hu : 0 < U) :
    exchange t U / gap t U ≤ 4*t^2/U^2 := by
  have hg : U ≤ gap t U := by rw [gap_split]; linarith [exchange_nonneg t U]
  calc
    _ ≤ exchange t U / U := div_le_div_of_nonneg_left (exchange_nonneg _ _) hu hg
    _ ≤ (4*t^2/U) / U := div_le_div_of_nonneg_right (exchange_upper t hu) hu.le
    _ = _ := by ring

end Dimer

end QM.Hubbard
end
