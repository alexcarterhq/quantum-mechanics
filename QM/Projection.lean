module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Ideal measurements

For a normalized vector the Born postulate assigns the event `P` probability
`weight P x`. The selective Lüders postulate uses `select` for the new vector.
The mathematics derives normalization, repeatability, joint probabilities,
non-disturbance for compatible tests and the first two moments from these choices.
No finite-dimensionality of the Hilbert space is needed.
-/

@[expose] public section
noncomputable section
namespace QM.Projective

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P Q : H →L[ℂ] H}

/-- Squared weight, also defined on a subnormalized branch. -/
def weight (P : H →L[ℂ] H) (x : H) : ℝ := ‖P x‖ ^ 2

theorem nonneg (P : H →L[ℂ] H) (x : H) : 0 ≤ weight P x := sq_nonneg _

@[simp] theorem weight_zero_iff (P : H →L[ℂ] H) (x : H) :
    weight P x = 0 ↔ P x = 0 := by simp [weight]

theorem weight_phase (P : H →L[ℂ] H) (x : H) {z : ℂ} (hz : ‖z‖ = 1) :
    weight P (z • x) = weight P x := by
  simp [weight, norm_smul, hz]

variable [CompleteSpace H]

theorem project_twice (hp : IsStarProjection P) (x : H) : P (P x) = P x := by
  change (P * P) x = P x
  rw [hp.isIdempotentElem.eq]

theorem expectation (hp : IsStarProjection P) (x : H) :
    ⟪x, P x⟫_ℂ = (weight P x : ℂ) := by
  have h := ContinuousLinearMap.adjoint_inner_right P x (P x)
  rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq,
    project_twice hp, inner_self_eq_norm_sq_to_K] at h
  rw [weight, Complex.ofReal_pow]
  exact h

theorem weight_add_complement (hp : IsStarProjection P) (x : H) :
    weight P x + weight (1 - P) x = ‖x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← expectation hp, ← expectation hp.one_sub,
    ← inner_add_right, ← add_apply, add_comm, sub_add_cancel, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem weight_le (hp : IsStarProjection P) (x : H) : weight P x ≤ ‖x‖ ^ 2 :=
  (le_add_of_nonneg_right (nonneg (1 - P) x)).trans_eq (weight_add_complement hp x)

theorem probability (hp : IsStarProjection P) {x : H} (hx : ‖x‖ = 1) :
    weight P x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonneg _ _, by simpa [hx] using weight_le hp x⟩

theorem certain_iff (hp : IsStarProjection P) {x : H} (hx : ‖x‖ = 1) :
    weight P x = 1 ↔ P x = x := by
  have h := weight_add_complement hp x
  rw [hx, one_pow] at h
  constructor
  · intro h1
    rw [h1, add_eq_left, weight_zero_iff, sub_apply, one_apply_eq_self, sub_eq_zero] at h
    exact h.symm
  · intro h1
    rw [weight, h1, hx, one_pow]

/-- A selective ideal measurement requires a possible outcome. -/
def select (P : H →L[ℂ] H) (x : H) (_ : 0 < weight P x) : H :=
  ‖P x‖⁻¹ • P x

omit [CompleteSpace H] in
theorem select_normalized (P : H →L[ℂ] H) (x : H) (h : 0 < weight P x) :
    ‖select P x h‖ = 1 := by
  have hn : ‖P x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (weight_zero_iff P x).mpr h.ne')
  rw [select, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hn]

omit [CompleteSpace H] in
theorem conditional (P Q : H →L[ℂ] H) (x : H) (h : 0 < weight P x) :
    weight Q (select P x h) = weight Q (P x) / weight P x := by
  unfold weight select
  rw [Q.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow, div_eq_mul_inv, mul_comm]

omit [CompleteSpace H] in
theorem product_rule (P Q : H →L[ℂ] H) (x : H) (h : 0 < weight P x) :
    weight Q (select P x h) * weight P x = weight Q (P x) := by
  rw [conditional, div_mul_cancel₀ _ h.ne']

theorem certain_on_repeat (hp : IsStarProjection P) (x : H) (h : 0 < weight P x) :
    weight P (select P x h) = 1 := by
  apply (certain_iff hp (select_normalized P x h)).mpr
  rw [select, P.map_smul_of_tower, project_twice hp]

omit [CompleteSpace H] in
/-- Zero-weight branches need no arbitrary conditional state. -/
theorem impossible_branch (Q : H →L[ℂ] H) {x : H} (h : weight P x = 0) :
    weight Q (P x) = 0 := by
  rw [(weight_zero_iff _ _).mp h, weight_zero_iff, map_zero]

omit [CompleteSpace H] in
theorem joint_symmetric (h : Commute P Q) (x : H) :
    weight Q (P x) = weight P (Q x) := by
  change ‖(Q * P) x‖ ^ 2 = ‖(P * Q) x‖ ^ 2
  rw [h.eq]

theorem nondisturbance (hp : IsStarProjection P) (hc : Commute P Q) (x : H) :
    weight Q (P x) + weight Q ((1 - P) x) = weight Q x := by
  rw [joint_symmetric hc, joint_symmetric ((Commute.one_left Q).sub_left hc)]
  exact weight_add_complement hp (Q x)

variable {ι : Type*} [Fintype ι]

/-- The events of a finite-outcome projection-valued measurement. -/
structure Family (ι : Type*) [Fintype ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  event : ι → H →L[ℂ] H
  projection : ∀ i, IsStarProjection (event i)
  orthogonal : ∀ i j, i ≠ j → event i * event j = 0
  complete : ∑ i, event i = 1

namespace Family
variable (M : Family ι H)

theorem weights_sum (x : H) :
    ∑ i, weight (M.event i) x = ‖x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← expectation (M.projection _)]
  rw [← inner_sum, ← _root_.sum_apply, M.complete, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem normalized {x : H} (hx : ‖x‖ = 1) :
    ∑ i, weight (M.event i) x = 1 := by rw [weights_sum, hx, one_pow]

/-- A subsequent test on a different branch has probability zero. -/
theorem exclusive {i j : ι} (hij : i ≠ j) (x : H) (h : 0 < weight (M.event j) x) :
    weight (M.event i) (select (M.event j) x h) = 0 := by
  rw [conditional]
  have hz : M.event i (M.event j x) = 0 := by
    change (M.event i * M.event j) x = _
    rw [M.orthogonal i j hij]
    rfl
  rw [(weight_zero_iff _ _).mpr hz, zero_div]

theorem total_probability {Q : H →L[ℂ] H} (hc : ∀ i, Commute (M.event i) Q)
    (x : H) : ∑ i, weight Q (M.event i x) = weight Q x := by
  simp_rw [joint_symmetric (hc _)]
  exact M.weights_sum (Q x)

/-- Spectral synthesis with a real value attached to each outcome. -/
def observable (a : ι → ℝ) : H →L[ℂ] H := ∑ i, (a i : ℂ) • M.event i

theorem selfAdjoint_observable (a : ι → ℝ) : IsSelfAdjoint (M.observable a) := by
  change star (M.observable a) = M.observable a
  unfold observable
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [star_smul, (M.projection i).isSelfAdjoint.star_eq]
    simp

theorem spectral_action (a : ι → ℝ) (i : ι) :
    M.observable a * M.event i = (a i : ℂ) • M.event i := by
  classical
  rw [observable, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, (M.projection i).isIdempotentElem.eq]
  · intro j _ hji
    rw [smul_mul_assoc, M.orthogonal j i hji, smul_zero]
  · simp

theorem first_moment (a : ι → ℝ) (x : H) :
    ⟪x, M.observable a x⟫_ℂ = ((∑ i, a i * weight (M.event i) x : ℝ) : ℂ) := by
  rw [observable, _root_.sum_apply, inner_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_apply, inner_smul_right, expectation (M.projection i), Complex.ofReal_mul]

theorem observable_square (a : ι → ℝ) :
    M.observable a * M.observable a = M.observable (fun i => a i ^ 2) := by
  conv_lhs => rhs; unfold observable
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, M.spectral_action, smul_smul, Complex.ofReal_pow, sq]

theorem second_moment (a : ι → ℝ) (x : H) :
    ‖M.observable a x‖ ^ 2 = ∑ i, a i ^ 2 * weight (M.event i) x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (M.selfAdjoint_observable a).star_eq]
  change ⟪x, (M.observable a * M.observable a) x⟫_ℂ = _
  rw [M.observable_square, M.first_moment]
  rfl

/-- Variance in centered form. -/
def variance (a : ι → ℝ) (x : H) : ℝ :=
  let μ := ∑ i, a i * weight (M.event i) x
  ∑ i, (a i - μ) ^ 2 * weight (M.event i) x

theorem variance_nonneg (a : ι → ℝ) (x : H) : 0 ≤ M.variance a x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (nonneg _ _)

theorem variance_eq (a : ι → ℝ) {x : H} (hx : ‖x‖ = 1) :
    M.variance a x = ‖M.observable a x‖ ^ 2 - (∑ i, a i * weight (M.event i) x) ^ 2 := by
  let μ := ∑ i, a i * weight (M.event i) x
  rw [M.second_moment]
  change ∑ i, (a i - μ) ^ 2 * weight (M.event i) x = (∑ i, a i ^ 2 * weight (M.event i) x) - μ ^ 2
  calc
    _ = ∑ i, (a i ^ 2 * weight (M.event i) x - (2 * μ) * (a i * weight (M.event i) x)
          + μ ^ 2 * weight (M.event i) x) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, M.normalized hx]
      dsimp [μ]
      ring

end Family
end QM.Projective
