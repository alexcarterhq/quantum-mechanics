module

public import QM.Hubbard.DimerGround
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Exact variational principle on the half-filled sector

Complete the energy form into squared residuals, including the
decoupled odd singlet and the three triplet components.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (gap gap_nonneg)

def remainder (t U : ℝ) (x y z r a c : ℂ) : ℝ :=
  let J := exchange t U
  ‖(J : ℂ)*x - 2*t*y‖ ^ 2 + ‖-2*(t : ℂ)*x + ((U : ℂ)+J)*y‖ ^ 2 +
    gap t U * (U+J) * ‖z‖ ^ 2 + gap t U * J * (‖r‖ ^ 2 + ‖a‖ ^ 2 + ‖c‖ ^ 2)

theorem remainder_nonneg (t U : ℝ) (x y z r a c : ℂ) : 0 ≤ remainder t U x y z r a c := by
  have hg := gap_nonneg t U
  have he := exchange_nonneg t U
  have hu := upper_nonneg t U
  dsimp [remainder]
  positivity

theorem form_identity (t U : ℝ) (x y z r a c : ℂ) :
    let v := state x y z r a c
    (gap t U : ℂ) * (⟪v, H t U v⟫_ℂ + (exchange t U : ℂ)*⟪v,v⟫_ℂ) =
      (remainder t U x y z r a c : ℂ) := by
  dsimp only [remainder]
  have h : (exchange t U : ℂ) * ((U : ℂ) + exchange t U) = 4 * (t : ℂ)^2 := by
    exact_mod_cast exchange_eq t U
  rw [H_state, state_inner, state_inner, gap_split]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    ← Complex.conj_mul', map_add, map_sub, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]
  linear_combination (conj x*x + conj y*y)*h

theorem variational_identity (t U : ℝ) (x y z r a c : ℂ) :
    let v := state x y z r a c
    gap t U * ((⟪v, H t U v⟫_ℂ).re + exchange t U * ‖v‖ ^ 2) =
      remainder t U x y z r a c := by
  have h := congrArg Complex.re (form_identity t U x y z r a c)
  have hq (v : Vec) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    hq] at h
  exact h

theorem variational_bound (t U : ℝ) {v : Vec} (hv : v ∈ twoSpace) :
    -exchange t U * ‖v‖ ^ 2 ≤ (⟪v, H t U v⟫_ℂ).re := by
  obtain ⟨x,y,z,r,a,c,rfl⟩ := sector_state hv
  by_cases hg : gap t U = 0
  · obtain ⟨rfl,rfl⟩ := (BoseHubbard.Dimer.gap_zero _ _).mp hg
    simp [H_state, state_inner, exchange, hg]
  rw [neg_mul, neg_le_iff_add_nonneg']
  apply nonneg_of_mul_nonneg_right _ (lt_of_le_of_ne (gap_nonneg _ _) (Ne.symm hg))
  rw [add_comm, variational_identity]
  exact remainder_nonneg _ _ _ _ _ _ _ _

theorem mean_ground {t : ℝ} (ht : t ≠ 0) (U : ℝ) :
    (⟪ground t U, H t U (ground t U)⟫_ℂ).re = -exchange t U := by
  rw [ground_eigenvector, inner_smul_right, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, ground_norm ht, one_pow, mul_one]

theorem least_mean {t : ℝ} (ht : t ≠ 0) (U : ℝ) :
    IsLeast {E : ℝ | ∃ v ∈ twoSpace, ‖v‖ = 1 ∧ (⟪v,H t U v⟫_ℂ).re = E}
      (-exchange t U) := by
  refine ⟨⟨_, (ground_singlet t U).1, ground_norm ht U, mean_ground ht U⟩, ?_⟩
  rintro E ⟨v,hv,hn,rfl⟩
  simpa [hn] using variational_bound t U hv

theorem minimizing_iff {t : ℝ} (ht : t ≠ 0) (U : ℝ) {v : Vec} (hv : v ∈ twoSpace) :
    (⟪v,H t U v⟫_ℂ).re = -exchange t U * ‖v‖ ^ 2 ↔ ∃ k : ℂ, v = k • ground t U := by
  constructor
  · obtain ⟨x,y,z,r,a,c,rfl⟩ := sector_state hv
    intro he
    have hg := gap_pos ht U
    have hj := exchange_pos ht U
    have hu := upper_pos ht U
    have hr := (variational_identity t U x y z r a c).symm
    dsimp only [remainder] at hr
    rw [he, neg_mul (exchange t U), neg_add_cancel, mul_zero] at hr
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      mul_eq_zero, or_iff_right (mul_pos hg hu).ne',
      mul_eq_zero, or_iff_right (mul_pos hg hj).ne',
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hr
    simp only [sq_eq_zero_iff, norm_eq_zero] at hr
    obtain ⟨⟨⟨hx,hy⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := hr
    rw [evenOdd_state]
    have heig : H t U (evenOdd x y 0) = ((-exchange t U : ℝ) : ℂ) • evenOdd x y 0 := by
      rw [singlet_equations, Complex.ofReal_neg]
      refine ⟨?_, ?_, by simp⟩
      · linear_combination hx
      linear_combination hy
    obtain ⟨k,hk⟩ := (ground_ray ht U (evenOdd_sector _ _ _)).mp heig
    refine ⟨k * (‖groundVector t U‖ : ℂ), ?_⟩
    have hn : (‖groundVector t U‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (groundVector_ne_zero ht U))
    rw [hk, ground, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rintro ⟨k,rfl⟩
  rw [map_smul, ground_eigenvector, smul_comm k, inner_smul_right, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

end Dimer

end QM.Hubbard
end
