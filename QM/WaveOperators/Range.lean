module

public import QM.WaveOperators.Limit
import Mathlib.Tactic.Linarith

/-!
# Scattering subspaces

For either time direction, the range consists exactly of the interacting
states with a free asymptote. It reduces the interacting group. The adjoint
recovers the asymptote there and vanishes on the orthogonal complement.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology ComplexInnerProductSpace

namespace QM.WaveOperators.WaveOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V V₀ : Dynamics H} {d : Direction} (Ω : WaveOperator V V₀ d)

/-- Intertwining of the strongly continuous groups at every finite time. -/
theorem intertwines (r : ℝ) (x : H) : V.U r (Ω.W x) = Ω.W (V₀.U r x) := by
  have h := (Ω.converges x).comp (tendsto_atTop_add_const_right atTop (d.time r) tendsto_id)
  refine tendsto_nhds_unique (((V.U r).continuous.tendsto _).comp h) ?_
  refine (Ω.converges (V₀.U r x)).congr' (Eventually.of_forall fun t => ?_)
  change comparison V V₀ (d.time t) (V₀.U r x) =
    V.U r (comparison V V₀ (d.time (t + d.time r)) x)
  rw [d.time_add, d.time_time, comparison_apply, comparison_apply, V₀.compose, V.compose,
    neg_add_rev, add_neg_cancel_left]

/-- A state is an asymptote exactly when the two physical trajectories
approach one another in the Hilbert norm. -/
theorem asymptote_iff (x y : H) :
    Tendsto (fun t => ‖V.U (d.time t) y - V₀.U (d.time t) x‖) atTop (𝓝 0) ↔ Ω.W x = y := by
  have he (t : ℝ) : ‖V.U (d.time t) y - V₀.U (d.time t) x‖ =
      dist (comparison V V₀ (d.time t) x) y := by
    rw [← dist_eq_norm, dist_comm, ← V.dist_map (-(d.time t)), V.cancel, comparison_apply]
  simp only [he, ← tendsto_iff_dist_tendsto_zero]
  exact ⟨tendsto_nhds_unique (Ω.converges x), fun h => h ▸ Ω.converges x⟩

theorem asymptotic (x : H) :
    Tendsto (fun t => ‖V.U (d.time t) (Ω.W x) - V₀.U (d.time t) x‖) atTop (𝓝 0) :=
  (Ω.asymptote_iff x _).mpr rfl

/-- The scattering subspace in the specified time direction. -/
abbrev range : Submodule ℂ H := Ω.W.toLinearMap.range

theorem mem_range (y : H) : y ∈ Ω.range ↔ ∃ x, Ω.W x = y := Iff.rfl

theorem range_closed : IsClosed (Ω.range : Set H) :=
  Ω.W.isometry.isClosedEmbedding.isClosed_range

theorem mem_range_iff_asymptote (y : H) :
    y ∈ Ω.range ↔ ∃ x, Tendsto (fun t => ‖V.U (d.time t) y - V₀.U (d.time t) x‖)
      atTop (𝓝 0) := by
  simp only [Ω.asymptote_iff, Ω.mem_range]

/-- Reversing the comparison gives a strong limit precisely on the range. -/
theorem range_eq_reverse : Ω.range = convergentStates V₀ V d := by
  ext y
  rw [Ω.mem_range_iff_asymptote, mem_convergentStates]
  apply exists_congr
  intro x
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  have he (t : ℝ) : ‖V.U (d.time t) y - V₀.U (d.time t) x‖ =
      dist (comparison V₀ V (d.time t) y) x := by
    rw [← dist_eq_norm, ← V₀.dist_map (-(d.time t)), V₀.cancel, comparison_apply]
  simp only [he]

theorem surjective_iff_reverse :
    Function.Surjective Ω.W ↔ Nonempty (WaveOperator V₀ V d) := by
  rw [exists_iff, ← Ω.range_eq_reverse, LinearMap.range_eq_top]
  rfl

theorem in_range {x : H} (hx : x ∈ Ω.range) (s : ℝ) : V.U s x ∈ Ω.range := by
  obtain ⟨u, rfl⟩ := (Ω.mem_range x).mp hx
  exact (Ω.mem_range _).mpr ⟨V₀.U s u, (Ω.intertwines s u).symm⟩

theorem in_orthogonal {x : H} (hx : x ∈ Ω.rangeᗮ) (s : ℝ) : V.U s x ∈ Ω.rangeᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [← V.inner (-s), V.cancel]
  exact hx _ (Ω.in_range hy _)

/-- The adjoint of the wave operator on the interacting space. -/
abbrev back : H →L[ℂ] H := Ω.W.toContinuousLinearMap.adjoint

theorem back_inner (x y : H) : ⟪Ω.back y, x⟫ = ⟪y, Ω.W x⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

@[simp] theorem back_apply (x : H) : Ω.back (Ω.W x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [Ω.back_inner, Ω.W.inner_map_map]

theorem back_zero_iff (y : H) : Ω.back y = 0 ↔ y ∈ Ω.rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h x hx
    obtain ⟨u, rfl⟩ := (Ω.mem_range x).mp hx
    rw [← Ω.back_inner, h, inner_zero_left]
  · intro hy
    apply ext_inner_right ℂ
    intro u
    rw [Ω.back_inner, inner_zero_left]
    exact hy _ ((Ω.mem_range _).mpr ⟨u, rfl⟩)

theorem back_intertwines (r : ℝ) (y : H) : Ω.back (V.U r y) = V₀.U r (Ω.back y) := by
  apply ext_inner_right ℂ
  intro x
  rw [Ω.back_inner, ← V.inner (-r), V.cancel, Ω.intertwines, ← Ω.back_inner,
    ← V₀.inner (-r) (V₀.U r _), V₀.cancel]

theorem back_reconstructs_iff (y : H) : Ω.W (Ω.back y) = y ↔ y ∈ Ω.range := by
  rw [Ω.mem_range]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨x, rfl⟩
    rw [Ω.back_apply]

/-- Exact norm deficit after extracting the asymptotic free state. -/
theorem back_defect (y : H) : ‖y - Ω.W (Ω.back y)‖ ^ 2 = ‖y‖ ^ 2 - ‖Ω.back y‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), ← Ω.back_inner, inner_self_eq_norm_sq, Ω.W.norm_map]
  ring

theorem back_norm_le (y : H) : ‖Ω.back y‖ ≤ ‖y‖ := by
  nlinarith [Ω.back_defect y, sq_nonneg ‖y - Ω.W (Ω.back y)‖, norm_nonneg y, norm_nonneg (Ω.back y)]

theorem back_norm_eq_iff (y : H) : ‖Ω.back y‖ = ‖y‖ ↔ y ∈ Ω.range := by
  constructor
  · intro hy
    have h := Ω.back_defect y
    rw [hy, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    exact (Ω.back_reconstructs_iff y).mp h.symm
  · intro hy
    obtain ⟨x, rfl⟩ := (Ω.mem_range y).mp hy
    rw [Ω.back_apply, Ω.W.norm_map]

end QM.WaveOperators.WaveOperator
