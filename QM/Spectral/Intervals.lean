module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interval estimates control arbitrary energy sets

An upper bound by a multiple of interval length for every half-open
interval extends to every subset of the line, even a non-Borel set.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Set
open scoped ENNReal

theorem le_volume_of_Ioc (μ : Measure ℝ)
    (hb : ∀ a b : ℝ, a < b → μ (Ioc a b) ≤ ENNReal.ofReal (b-a)) (s : Set ℝ) :
    μ s ≤ volume s := by
  have hm : μ.toOuterMeasure ≤ StieltjesFunction.id.outer := by
    apply OuterMeasure.le_ofFunction.mpr
    intro t
    rw [StieltjesFunction.length_eq]
    refine le_iInf fun a => le_iInf fun b => le_iInf fun ht => ?_
    have hsub : t ⊆ Ioc a b := by
      intro x hx
      obtain ⟨y,hy⟩ := exists_lt x
      exact ht ⟨hx,notMem_botSet_of_lt hy⟩
    apply (measure_mono (μ := μ) hsub).trans
    rcases lt_or_ge a b with hab | hab
    · exact hb a b hab
    · rw [Ioc_eq_empty_of_le hab, measure_empty]
      exact zero_le
  have hmeas : (inferInstance : MeasurableSpace ℝ) ≤ StieltjesFunction.id.outer.caratheodory :=
    StieltjesFunction.id.borel_le_measurable
  have hvol : (volume : Measure ℝ) = StieltjesFunction.id.outer.toMeasure hmeas := by
    apply Measure.ext_of_Ioc
    intro a b _
    rw [Real.volume_Ioc, toMeasure_apply _ _ measurableSet_Ioc,
      StieltjesFunction.outer_Ioc]
    rfl
  rw [hvol]
  exact (hm s).trans (le_toMeasure_apply _ _ _)

theorem le_mul_volume_of_Ioc (μ : Measure ℝ) {C : ℝ≥0∞} (hc : C ≠ 0) (hfin : C ≠ ∞)
    (hb : ∀ a b : ℝ, a < b → μ (Ioc a b) ≤ C * ENNReal.ofReal (b-a)) (s : Set ℝ) :
    μ s ≤ C * volume s := by
  apply (ENNReal.inv_mul_le_iff hc hfin).mp
  apply le_volume_of_Ioc (C⁻¹ • μ)
  intro a b hab
  exact (ENNReal.inv_mul_le_iff hc hfin).mpr (hb a b hab)

end QM.Spectral
