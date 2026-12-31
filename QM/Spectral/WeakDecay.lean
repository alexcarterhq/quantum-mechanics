module

public import QM.Spectral.Decay

/-!
# Vanishing transition amplitudes on absolutely continuous energy subspaces
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Polarization for a potentially non-self-adjoint map. -/
theorem overlap_polarization (U : H →L[ℂ] H) (y x : H) :
    ⟪y,U x⟫_ℂ = 1/4 * ((⟪y+x,U (y+x)⟫_ℂ - ⟪y-x,U (y-x)⟫_ℂ) -
      I * (⟪y+I • x,U (y+I • x)⟫_ℂ - ⟪y-I • x,U (y-I • x)⟫_ℂ)) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  linear_combination ((⟪y,U x⟫_ℂ - ⟪x,U y⟫_ℂ) / 2) * Complex.I_sq

variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem event_inner (s : Set ℝ) (x y : H) (t : ℝ) :
    ⟪y,evolve T sa h t (event T sa s x)⟫_ℂ =
      ⟪event T sa s y, evolve T sa h t (event T sa s x)⟫_ℂ := by
  have hp := event_projection T sa s
  have hc : event T sa s (evolve T sa h t (event T sa s x)) =
      evolve T sa h t (event T sa s (event T sa s x)) :=
    DFunLike.congr_fun (commute_event T sa h t s).eq.symm _
  rw [← ContinuousLinearMap.adjoint_inner_right (event T sa s) y
    (evolve T sa h t (event T sa s x))]
  rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq, hc,
    Projective.project_twice hp]

/-- A sharp event supported on the absolutely continuous part has weak
decay against every fixed test vector. Both time directions are included. -/
theorem event_weak_decay (s : Set ℝ)
    (ha : ∀ u, (resolution T sa).diagonalMeasure (event T sa s u) ≪ volume)
    (x y : H) :
    Tendsto (fun t => ⟪y, evolve T sa h t (event T sa s x)⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  have hd (z : H) := autocorrelation_decay h T sa _ (ha z)
  have ht := (((hd (y+x)).sub (hd (y-x))).sub
    (((hd (y+I • x)).sub (hd (y-I • x))).const_mul I)).const_mul (1/4:ℂ)
  simp only [sub_zero, mul_zero, map_add, map_sub, map_smul] at ht
  simp_rw [event_inner T sa h s x y, overlap_polarization _ (event T sa s y) (event T sa s x)]
  simpa only [map_add, map_sub, map_smul] using ht

end QM.Spectral
