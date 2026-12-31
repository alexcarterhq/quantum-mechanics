module

public import QM.Projection

/-!
# A sharp test detects disturbance

The first apparatus is a finite projective measurement. Its outcome is
discarded. For a sharp second event Q it suffices to consider inputs that
initially pass Q with certainty. Preservation of certainty on those inputs
already forces every projection of the first apparatus to commute with Q.
-/

@[expose] public section
noncomputable section

namespace QM.Projective.Family

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] (M : Family ι H)
variable {Q : H →L[ℂ] H}

/-- Discarding the classical outcome adds the probabilities of the branches. -/
def unread (Q : H →L[ℂ] H) (x : H) : ℝ :=
  ∑ i, weight Q (M.event i x)

theorem unread_nonneg (Q : H →L[ℂ] H) (x : H) : 0 ≤ M.unread Q x :=
  Finset.sum_nonneg fun _ _ => nonneg _ _

theorem unread_complement (hq : IsStarProjection Q) (x : H) :
    M.unread Q x + M.unread (1 - Q) x = ‖x‖ ^ 2 := by
  unfold unread
  rw [← Finset.sum_add_distrib]
  simp_rw [weight_add_complement hq]
  exact M.weights_sum x

theorem unread_le (hq : IsStarProjection Q) (x : H) : M.unread Q x ≤ ‖x‖ ^ 2 :=
  (le_add_of_nonneg_right (M.unread_nonneg (1 - Q) x)).trans_eq (M.unread_complement hq x)

/-- The probability lost on an initially certain input is precisely the
sum of squared norms that fall outside the range of Q. -/
theorem loss (hq : IsStarProjection Q) (x : H) (hx : Q x = x) :
    weight Q x - M.unread Q x = ∑ i, ‖M.event i x - Q (M.event i x)‖ ^ 2 := by
  rw [weight, hx, ← M.unread_complement hq, add_sub_cancel_left]
  simp only [unread, weight, sub_apply, one_apply_eq_self]

theorem certain_unread_iff (hq : IsStarProjection Q) {x : H} (hx : ‖x‖ = 1) :
    M.unread Q x = 1 ↔ ∀ i, Q (M.event i x) = M.event i x := by
  have h := M.unread_complement hq x
  rw [hx, one_pow] at h
  have hz : M.unread Q x = 1 ↔ M.unread (1 - Q) x = 0 := by
    constructor
    · intro h'
      rw [h', add_eq_left] at h
      exact h
    · intro h'
      rwa [h', add_zero] at h
  rw [hz, unread, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => nonneg _ _)]
  simp only [Finset.mem_univ, forall_const, weight_zero_iff, sub_apply,
    one_apply_eq_self, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

private theorem stable_to_commute (hq : IsStarProjection Q)
    (h : ∀ x : H, ‖x‖ = 1 → Q x = x → M.unread Q x = 1) (i : ι) :
    Commute (M.event i) Q := by
  have hfix (y : H) (hy : Q y = y) : Q (M.event i y) = M.event i y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny]
    have he := (M.certain_unread_iff hq hn).mp
      (h _ hn (by rw [Q.map_smul_of_tower, hy])) i
    rw [(M.event i).map_smul_of_tower, Q.map_smul_of_tower] at he
    exact smul_right_injective H (inv_ne_zero hny) he
  have he : Q * M.event i * Q = M.event i * Q := by
    apply ContinuousLinearMap.ext
    intro x
    exact hfix (Q x) (project_twice hq x)
  have hadj := congrArg star he
  rw [star_mul, star_mul, star_mul, hq.isSelfAdjoint.star_eq,
    (M.projection i).isSelfAdjoint.star_eq, ← mul_assoc] at hadj
  exact he.symm.trans hadj

/-- Lüders' non-disturbance criterion, tested only on the range of Q. -/
theorem preserves_certainty_iff (hq : IsStarProjection Q) :
    (∀ x : H, ‖x‖ = 1 → Q x = x → M.unread Q x = 1) ↔ ∀ i, Commute (M.event i) Q := by
  refine ⟨M.stable_to_commute hq, fun hc x hx he => ?_⟩
  rw [unread, M.total_probability hc, weight, he, hx, one_pow]

theorem nondisturbance_iff (hq : IsStarProjection Q) :
    (∀ x : H, ‖x‖ = 1 → M.unread Q x = weight Q x) ↔ ∀ i, Commute (M.event i) Q := by
  constructor
  · intro h
    apply (M.preserves_certainty_iff hq).mp
    intro x hx he
    rw [h x hx, weight, he, hx, one_pow]
  · exact fun hc x _ => M.total_probability hc x

/-- An incompatible pair admits a normalized input which certainly passes
the second test before the measurement and can fail it afterwards. -/
theorem disturbance_witness (hq : IsStarProjection Q) (i : ι) (hi : ¬ Commute (M.event i) Q) :
    ∃ x : H, ‖x‖ = 1 ∧ Q x = x ∧ M.unread Q x < 1 := by
  by_contra h
  apply hi
  apply (M.preserves_certainty_iff hq).mp _ i
  intro x hx he
  have hle := M.unread_le hq x
  rw [hx, one_pow] at hle
  exact hle.eq_or_lt.resolve_right fun lt => h ⟨x, hx, he, lt⟩

end QM.Projective.Family
