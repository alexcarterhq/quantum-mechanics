module

public import QM.Lueders
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Lüders' criterion for bounded observables

For a finite spectral decomposition the state after an unread measurement
evaluates B as the initial state evaluates the sum of its diagonal blocks.
The original and measured expectations coincide on every unit vector if and
only if B commutes with the measured observable, provided distinct outcomes
carry distinct values. This distinction matters for degenerate measurements.
-/

@[expose] public section
noncomputable section

namespace QM.Projective.Family

open scoped InnerProductSpace
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] (M : Family ι H)
variable (B : H →L[ℂ] H)

/-- The Heisenberg-picture action of an unread ideal measurement. -/
def pinch : H →L[ℂ] H := ∑ i, M.event i * B * M.event i

theorem pinch_right (i : ι) : M.pinch B * M.event i = M.event i * B * M.event i := by
  classical
  rw [pinch, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, (M.projection i).isIdempotentElem.eq]
  · intro j _ hji
    rw [mul_assoc, M.orthogonal j i hji, mul_zero]
  · simp

theorem pinch_left (i : ι) : M.event i * M.pinch B = M.event i * B * M.event i := by
  classical
  rw [pinch, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, (M.projection i).isIdempotentElem.eq]
  · intro j _ hji
    rw [← mul_assoc, ← mul_assoc, M.orthogonal i j hji.symm, zero_mul, zero_mul]
  · simp

theorem pinch_commute (i : ι) : Commute (M.event i) (M.pinch B) :=
  (M.pinch_left B i).trans (M.pinch_right B i).symm

theorem fixed_iff : M.pinch B = B ↔ ∀ i, Commute (M.event i) B := by
  constructor
  · intro he i
    exact he ▸ M.pinch_commute B i
  · intro hc
    calc
      _ = ∑ i, B * M.event i := Finset.sum_congr rfl fun i _ => by
        rw [(hc i).eq, mul_assoc, (M.projection i).isIdempotentElem.eq]
      _ = _ := by rw [← Finset.mul_sum, M.complete, mul_one]

theorem pinch_twice : M.pinch (M.pinch B) = M.pinch B :=
  (M.fixed_iff _).mpr (M.pinch_commute B)

theorem pinch_expectation (x : H) :
    ⟪x, M.pinch B x⟫_ℂ = ∑ i, ⟪M.event i x, B (M.event i x)⟫_ℂ := by
  rw [pinch, _root_.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := ContinuousLinearMap.adjoint_inner_right (M.event i) x (B (M.event i x))
  rw [← ContinuousLinearMap.star_eq_adjoint, (M.projection i).isSelfAdjoint.star_eq] at hp
  exact hp

theorem pinch_projection {Q : H →L[ℂ] H} (hq : IsStarProjection Q) (x : H) :
    ⟪x, M.pinch Q x⟫_ℂ = (M.unread Q x : ℂ) := by
  rw [pinch_expectation, unread, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => expectation hq _

omit [CompleteSpace H] in
/-- Reconstruction from expectations only requires normalized pure preparations. -/
theorem from_expectations {A C : H →L[ℂ] H}
    (he : ∀ x : H, ‖x‖ = 1 → ⟪x, A x⟫_ℂ = ⟪x, C x⟫_ℂ) : A = C := by
  have hu (x : H) : ⟪x, A x⟫_ℂ = ⟪x, C x⟫_ℂ := by
    by_cases hx : x = 0
    · simp [hx]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hunit : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h := he _ hunit
    rw [map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal] at h
    have hc : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)
    exact mul_left_cancel₀ hc (mul_left_cancel₀ hc h)
  have h : A.toLinearMap = C.toLinearMap := (ext_inner_map _ _).mp fun x => by
    change ⟪A x, x⟫_ℂ = ⟪C x, x⟫_ℂ
    rw [← inner_conj_symm (A x) x, ← inner_conj_symm (C x) x, hu]
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x

theorem preserves_expectations_iff :
    (∀ x : H, ‖x‖ = 1 → (∑ i, ⟪M.event i x, B (M.event i x)⟫_ℂ) = ⟪x, B x⟫_ℂ) ↔
      ∀ i, Commute (M.event i) B := by
  rw [← M.fixed_iff B]
  simp_rw [← M.pinch_expectation]
  exact ⟨fun he => from_expectations he, fun he x _ => by rw [he]⟩

variable (a : ι → ℝ)

theorem spectral_action_left (i : ι) :
    M.event i * M.observable a = (a i : ℂ) • M.event i := by
  have h := congrArg star (M.spectral_action a i)
  rw [star_mul, (M.projection i).isSelfAdjoint.star_eq, (M.selfAdjoint_observable a).star_eq,
    star_smul, (M.projection i).isSelfAdjoint.star_eq] at h
  simpa using h

/-- Distinct numerical outcomes force the off-diagonal blocks to vanish. -/
theorem off_diagonal (ha : Function.Injective a) (h : Commute (M.observable a) B)
    {i j : ι} (hij : i ≠ j) : M.event i * B * M.event j = 0 := by
  have hne : (a i : ℂ) - (a j : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hij (ha (Complex.ofReal_injective he)))
  have e : (a i : ℂ) • (M.event i * B * M.event j) =
      (a j : ℂ) • (M.event i * B * M.event j) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← M.spectral_action_left a i,
      mul_assoc (M.event i) (M.observable a) B, h.eq, ← mul_assoc, mul_assoc,
      M.spectral_action, mul_smul_comm]
  exact (smul_eq_zero.mp (by rw [sub_smul, e, sub_self] :
    ((a i : ℂ) - (a j : ℂ)) • (M.event i * B * M.event j) = 0)).resolve_left hne

theorem commute_iff (ha : Function.Injective a) :
    Commute (M.observable a) B ↔ ∀ i, Commute (M.event i) B := by
  constructor
  · intro h i
    classical
    calc
      M.event i * B = ∑ j, M.event i * B * M.event j := by
        rw [← Finset.mul_sum, M.complete, mul_one]
      _ = M.event i * B * M.event i := by
        rw [Finset.sum_eq_single i]
        · exact fun j _ hji => M.off_diagonal B a ha h hji.symm
        · simp
      _ = ∑ j, M.event j * B * M.event i := by
        rw [Finset.sum_eq_single i]
        · exact fun j _ hji => M.off_diagonal B a ha h hji
        · simp
      _ = B * M.event i := by rw [← Finset.sum_mul, ← Finset.sum_mul, M.complete, one_mul]
  · intro hc
    change M.observable a * B = B * M.observable a
    rw [observable, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ((hc i).smul_left (a i : ℂ)).eq

/-- Lüders' theorem for an arbitrary bounded second observable. -/
theorem lueders (ha : Function.Injective a) :
    (∀ x : H, ‖x‖ = 1 → (∑ i, ⟪M.event i x, B (M.event i x)⟫_ℂ) = ⟪x, B x⟫_ℂ) ↔
      Commute (M.observable a) B :=
  (M.preserves_expectations_iff B).trans (M.commute_iff B a ha).symm

end QM.Projective.Family
