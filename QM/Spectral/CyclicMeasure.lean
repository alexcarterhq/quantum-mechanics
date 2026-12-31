module

public import QM.Spectral.CyclicProjection
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Transfer of small spectral windows by absolute continuity
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set WOTSpectralMeasure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- For finite measures, absolute continuity transfers vanishing masses along
an arbitrary filter. The events need not be nested. -/
theorem measure_small {ι : Type*} {l : Filter ι} {A : ι → Set ℝ} {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    (ht : Tendsto (fun i => ν (A i)) l (𝓝 0)) :
    Tendsto (fun i => μ (A i)) l (𝓝 0) := by
  have hh : (∫⁻ r, μ.rnDeriv ν r ∂ν) ≠ ⊤ := by
    rw [Measure.lintegral_rnDeriv hac]
    exact measure_ne_top _ _
  have h := tendsto_setLIntegral_zero hh (s := A) ht
  simpa only [Measure.setLIntegral_rnDeriv hac] using h

theorem event_small_iff {ι : Type*} {l : Filter ι} {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (w : H) :
    Tendsto (fun i => ‖event T sa (A i) w‖) l (𝓝 0) ↔
    Tendsto (fun i => (resolution T sa).diagonalMeasure w (A i)) l (𝓝 0) := by
  simp_rw [diagonalMeasure_apply_eq_norm_sq _ _ _ (hA _)]
  constructor
  · intro h
    simpa only [zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero] using!
      ENNReal.tendsto_ofReal (h.pow 2)
  · intro h
    have ht := ((ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp h).sqrt
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _),ENNReal.toReal_zero,Real.sqrt_zero] using! ht

theorem event_small {ι : Type*} {l : Filter ι} {A : ι → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) {z w : H}
    (hac : (resolution T sa).diagonalMeasure z ≪ (resolution T sa).diagonalMeasure w)
    (ht : Tendsto (fun i => ‖event T sa (A i) w‖) l (𝓝 0)) :
    Tendsto (fun i => ‖event T sa (A i) z‖) l (𝓝 0) :=
  (event_small_iff T sa hA z).mpr
    (measure_small hac ((event_small_iff T sa hA w).mp ht))

theorem eventSpan_residual_ac (w z : H) :
    (resolution T sa).diagonalMeasure (z - (eventSpan T sa w).starProjection z) ≪
      (resolution T sa).diagonalMeasure z := by
  refine Measure.AbsolutelyContinuous.mk fun A ha hz => ?_
  have h := (diagonal_zero_iff T sa ha z).mp hz
  rw [diagonal_zero_iff T sa ha,map_sub,h]
  change 0 - (event T sa A * (eventSpan T sa w).starProjection) z = 0
  rw [eventSpan_commute]
  change 0 - (eventSpan T sa w).starProjection (event T sa A z) = 0
  rw [h,map_zero,sub_zero]

end QM.Spectral
