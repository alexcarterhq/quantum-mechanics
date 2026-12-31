module

public import QM.Spectral.Wiener
public import QM.Spectral.Events

/-!
# Point masses and the infinite-time survival probability
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
open scoped ENNReal

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem countable_atoms : {E : ℝ | μ {E} ≠ 0}.Countable := by
  have h := Measure.countable_meas_level_set_pos (μ := μ) (measurable_id (α := ℝ))
  simpa only [id_eq, Set.ofPred_eq_eq_singleton, pos_iff_ne_zero] using h

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem mixed_diagonal_mass :
    μ.prod ν (diagonal ℝ) = ∑' E : ℝ, ν {E} * μ {E} := by
  have hpre (E : ℝ) : Prod.mk E ⁻¹' diagonal ℝ = {E} := by
    ext y
    exact eq_comm
  rw [Measure.prod_apply measurableSet_diagonal]
  simp_rw [hpre]
  let s := {E : ℝ | ν {E} ≠ 0}
  have hs : s.Countable := countable_atoms ν
  have he : s.indicator (fun E => ν {E}) = fun E => ν {E} :=
    indicator_eq_self.mpr fun _ h => h
  have hn : Function.support (fun E : ℝ => ν {E} * μ {E}) ⊆ s :=
    fun E h he => h (by simp [he])
  rw [← tsum_subtype_eq_of_support_subset hn]
  rw [← lintegral_countable (fun E => ν {E}) hs]
  rw [← lintegral_indicator hs.measurableSet, he]

theorem collision_pair :
    HasSum (fun E : ℝ => μ.real {E} * ν.real {E}) ((μ.prod ν).real (diagonal ℝ)) := by
  have hf : (∑' E : ℝ, ν {E} * μ {E}) ≠ ∞ := by
    rw [← mixed_diagonal_mass]
    exact measure_ne_top _ _
  have ht := ENNReal.hasSum_toReal hf
  rw [Measure.real,mixed_diagonal_mass, ENNReal.tsum_toReal_eq (fun E =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simpa only [Measure.real, ENNReal.toReal_mul, mul_comm] using ht

theorem diagonal_mass :
    μ.prod μ (diagonal ℝ) = ∑' E : ℝ, μ {E} ^ 2 := by
  simp only [mixed_diagonal_mass,sq]

theorem collision_sum :
    HasSum (fun E : ℝ => μ.real {E} ^ 2) (collision μ) := by
  simpa only [sq,collision] using collision_pair μ μ

theorem collision_zero_iff :
    collision μ = 0 ↔ ∀ E : ℝ, μ {E} = 0 := by
  rw [collision,measureReal_eq_zero_iff,diagonal_mass,tsum_eq_zero_iff]
  simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem mean_survival_sum (x : H) :
    HasSum (fun E : ℝ => (‖event T sa {E} x‖ ^ 2) ^ 2)
      (collision ((resolution T sa).diagonalMeasure x)) := by
  convert collision_sum ((resolution T sa).diagonalMeasure x) using 1
  funext E
  congr 1
  rw [Measure.real,WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _
    (measurableSet_singleton _),ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

end QM.Spectral
