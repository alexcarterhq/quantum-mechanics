module

public import QM.Hubbard.MomentLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact η-pairing statistics and off-diagonal long-range order

For any two distinct sites, the modulus of the pair correlation
is n(L−n)/(L(L−1)). It depends on neither their separation nor
their location. At half filling it is at least 1/4 on every finite
lattice. The proof does not take a thermodynamic limit.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

open Moments

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {χ : ι → ℂ}

/-- Simultaneous double occupation is a legitimate projection. -/
theorem joint_projection (p q : ι) : IsStarProjection (doublon p * doublon q) :=
  by
    have he : Commute (doublon p) (doublon q) := by
      apply op_ext
      intro s
      rw [mul_apply_eq_comp, mul_apply_eq_comp, doublon_ket, doublon_ket]
      split_ifs <;> simp_all [doublon_ket]
    exact (doublon_projection p).mul (doublon_projection q) he

theorem etaState_doublon (hu : UnitWeights χ) (n : Count ι) (p : ι) :
    Projective.weight (doublon p) (etaState χ n) = (n.val : ℝ) / Fintype.card ι := by
  have hl : (Fintype.card ι : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨p⟩).ne'
  apply Complex.ofReal_injective
  rw [← Projective.expectation (doublon_projection p), Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, eq_div_iff hl, mul_comm]
  exact density_state hu n p

theorem etaState_occupations (hu : UnitWeights χ) (n : Count ι) (p : ι) :
    Projective.weight (occupation (up p)) (etaState χ n) = (n.val : ℝ) / Fintype.card ι ∧
    Projective.weight (occupation (down p)) (etaState χ n) = (n.val : ℝ) / Fintype.card ι := by
  rw [← etaState_doublon hu n p]
  simp only [Projective.weight, etaState, map_smul, up_tower, down_tower, and_self]

omit [LinearOrder ι] in
private theorem two_sites {p q : ι} (hpq : p ≠ q) :
    (Fintype.card ι : ℂ) * (Fintype.card ι - (1 : ℂ)) ≠ 0 := by
  have hl : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨p, q, hpq⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr (by exact_mod_cast hl.ne'))

theorem etaState_joint (hu : UnitWeights χ) (n : Count ι) {p q : ι} (hpq : p ≠ q) :
    Projective.weight (doublon p * doublon q) (etaState χ n) =
      (n.val : ℝ) * (n.val - (1 : ℝ)) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι - (1 : ℝ))) := by
  apply Complex.ofReal_injective
  rw [← Projective.expectation (joint_projection p q), mul_apply_eq_comp,
    ← doublon_inner p]
  push_cast
  rw [eq_div_iff (two_sites hpq), mul_comm]
  exact joint_state hu n hpq

def pairFraction (L n : ℕ) : ℝ := (n : ℝ) * (L - (n : ℝ)) / ((L : ℝ) * (L - (1 : ℝ)))

theorem coherence_eq (hu : UnitWeights χ) (n : Count ι) {p q : ι} (hpq : p ≠ q) :
    coherence χ p q (etaState χ n) = (pairFraction (Fintype.card ι) n.val : ℂ) := by
  rw [pairFraction]
  push_cast
  rw [eq_div_iff (two_sites hpq), mul_comm]
  exact coherence_state hu n hpq

theorem restore_phase (hu : UnitWeights χ) (x : State ι) (p q : ι) :
    ⟪x, pairCreate p (pairRemove q x)⟫_ℂ = conj (χ p) * χ q * coherence χ p q x := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  change ⟪pairRemove p x, pairRemove q x⟫_ℂ = _
  rw [coherence, weightedRemove, weightedRemove, smul_apply, smul_apply,
    inner_smul_left, inner_smul_right, starRingEnd_self_apply]
  have he (i : ι) : conj (χ i) * χ i = 1 := by
    rw [Complex.conj_mul', hu i, Complex.ofReal_one, one_pow]
  calc
    _ = (conj (χ p) * χ p) * (conj (χ q) * χ q) * ⟪pairRemove p x, pairRemove q x⟫_ℂ := by
      rw [he, he, one_mul, one_mul]
    _ = _ := by ring

/-- Pair transfer from q to p, including the full complex phase. -/
theorem etaState_correlation (hu : UnitWeights χ) (n : Count ι) {p q : ι} (hpq : p ≠ q) :
    ⟪etaState χ n, pairCreate p (pairRemove q (etaState χ n))⟫_ℂ =
      conj (χ p) * χ q * (pairFraction (Fintype.card ι) n.val : ℂ) := by
  rw [restore_phase hu, coherence_eq hu n hpq]

theorem etaState_correlation_norm (hu : UnitWeights χ) (n : Count ι) {p q : ι} (hpq : p ≠ q) :
    ‖⟪etaState χ n, pairCreate p (pairRemove q (etaState χ n))⟫_ℂ‖ =
      pairFraction (Fintype.card ι) n.val := by
  rw [etaState_correlation hu n hpq, norm_mul, norm_mul, RCLike.norm_conj, hu, hu,
    one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have hl : (1 : ℝ) < Fintype.card ι := by
    exact_mod_cast (Fintype.one_lt_card_iff.mpr ⟨p, q, hpq⟩)
  have hn : (n.val : ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.lt_succ_iff.mp n.isLt
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hl.le))

/-- Finite-size lower bound uniform over every pair of distinct sites. -/
theorem half_filled_correlation (hu : UnitWeights χ) (n : Count ι)
    (hn : 2 * n.val = Fintype.card ι) {p q : ι} (hpq : p ≠ q) :
    1 / 4 ≤ ‖⟪etaState χ n, pairCreate p (pairRemove q (etaState χ n))⟫_ℂ‖ := by
  rw [etaState_correlation_norm hu n hpq, pairFraction]
  have hl : (1 : ℝ) < Fintype.card ι := by
    exact_mod_cast (Fintype.one_lt_card_iff.mpr ⟨p, q, hpq⟩)
  have he : 2 * (n.val : ℝ) = Fintype.card ι := by exact_mod_cast hn
  rw [le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hl)), ← he]
  nlinarith

end QM.Hubbard
end
