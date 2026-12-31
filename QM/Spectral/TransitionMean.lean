module

public import QM.Spectral.TimePair

/-!
# The complete time-averaged transition law for a self-adjoint generator
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem sharp_diagonal (x : H) (E : ℝ) :
    ⟪x,event T sa {E} x⟫_ℂ = (((resolution T sa).diagonalMeasure x).real {E} : ℂ) := by
  rw [Projective.expectation (event_projection T sa {E}),Measure.real,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ (measurableSet_singleton _),
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem diagonal_time_pair (x y : H) :
    TimePair (fun t => ⟪x,evolve T sa h t x⟫_ℂ) (fun E => ⟪x,event T sa {E} x⟫_ℂ)
      (fun t => ⟪y,evolve T sa h t y⟫_ℂ) (fun E => ⟪y,event T sa {E} y⟫_ℂ) := by
  let μ := (resolution T sa).diagonalMeasure x
  let ν := (resolution T sa).diagonalMeasure y
  refine ⟨continuous_const.inner (strong_continuity T sa h x),
    continuous_const.inner (strong_continuity T sa h y),
    ((μ.prod ν).real (Set.diagonal ℝ) : ℂ),?_,?_⟩
  · simp_rw [sharp_diagonal, Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact Complex.hasSum_ofReal.mpr (collision_pair μ ν)
  · simp_rw [autocorrelation]
    exact mixed_wiener h μ ν

theorem polarize_time_pair {g b : ℝ → ℂ}
    (ha : ∀ u : H, TimePair (fun t => ⟪u,evolve T sa h t u⟫_ℂ)
      (fun E => ⟪u,event T sa {E} u⟫_ℂ) g b) (x y : H) :
    TimePair (fun t => ⟪y,evolve T sa h t x⟫_ℂ) (fun E => ⟪y,event T sa {E} x⟫_ℂ) g b := by
  have hw := (((ha (y+x)).sub (ha (y-x))).sub
    (((ha (y+I • x)).sub (ha (y-I • x))).scale I)).scale (1/4)
  convert hw using 1
  · exact funext fun t => overlap_polarization _ y x
  · exact funext fun E => overlap_polarization _ y x

/-- For two independently chosen transitions the product average
is the sum over their common sharp energies. -/
theorem transition_time_pair (x y u v : H) :
    TimePair (fun t => ⟪y,evolve T sa h t x⟫_ℂ) (fun E => ⟪y,event T sa {E} x⟫_ℂ)
      (fun t => ⟪v,evolve T sa h t u⟫_ℂ) (fun E => ⟪v,event T sa {E} u⟫_ℂ) := by
  apply polarize_time_pair T sa h _ x y
  intro z
  exact (polarize_time_pair T sa h (fun w => diagonal_time_pair T sa h w z) u v).swap

include h in
theorem transition_series (x y : H) :
    Summable (fun E : ℝ => ‖⟪y,event T sa {E} x⟫_ℂ‖ ^ 2) := by
  obtain ⟨r,hr,_⟩ := (transition_time_pair T sa h x y x y).square
  exact ⟨r,hr⟩

/-- Energies are summed after taking the coherent amplitude inside
each degenerate eigenspace. No simplicity or discreteness is required. -/
theorem transition_mean (x y : H) :
    Tendsto (timeMean (fun t => ‖⟪y,evolve T sa h t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 (∑' E : ℝ, ‖⟪y,event T sa {E} x⟫_ℂ‖ ^ 2)) := by
  obtain ⟨_,hr,ht⟩ := (transition_time_pair T sa h x y x y).square
  rwa [hr.tsum_eq]

theorem transition_vanish (x y : H) (hx : ∀ E : ℝ, event T sa {E} x = 0) :
    Tendsto (timeMean (fun t => ‖⟪y,evolve T sa h t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 0) := by
  simpa [hx] using transition_mean T sa h x y

end QM.Spectral
