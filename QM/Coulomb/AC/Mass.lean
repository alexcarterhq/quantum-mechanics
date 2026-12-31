module

public import QM.Coulomb.AC.Mixture
public import QM.Coulomb.AC.Scale
public import QM.Spectral.WindowBound

/-!
# A bound linear in the width of the energy window
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Set PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped ENNReal

variable (H : HydrogenAtom 3) (w : Window) (x : X) {r : ℝ}

theorem selected_norm (hr : r ∈ Icc (1:ℝ) (9/8)) :
    ‖energyFilter H (Metric.ball w.E w.δ) (dilation r x)‖ ≤
      2 * w.δ * ‖solve H w r x‖ := by
  obtain ⟨hu,he⟩ := solve_equation H w hr x
  exact (Spectral.window_norm_bound _ (closure_self_adjoint H) hr.1 w.width_pos.le
    (dilation r x) ⟨_,hu⟩ he).trans
    (mul_le_mul_of_nonneg_left (dilation_contraction hr.1 _)
      (mul_nonneg (by norm_num) w.width_pos.le))

theorem branch_window (hr : r ∈ Icc (1:ℝ) (9/8)) :
    branch H x r (Metric.ball w.E w.δ) ≤
      ENNReal.ofReal (4 * w.δ) * ENNReal.ofReal (density H w x r) := by
  rw [branch_apply, stretch, max_eq_left hr.1, energyMeasure,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ measurableSet_ball,
    ← ENNReal.ofReal_mul (weight_nonneg hr),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) w.width_pos.le), density_eq H w x hr]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (selected_norm H w x hr) 2)
    (weight_nonneg hr)).trans
  exact le_of_eq (by ring)

/-- The weighted spectral measure of the dilated states is bounded on any
open ball of positive center. No lower bound on the width is required. -/
theorem mixture_window :
    mixture H x (Metric.ball w.E w.δ) ≤ ENNReal.ofReal (6 / w.E * ‖x‖ ^ 2 * w.δ) := by
  rw [mixture_apply H x measurableSet_ball]
  let μ : Measure ℝ := volume.restrict (Ioc (1:ℝ) (9/8))
  have hm : AEMeasurable (fun r => ENNReal.ofReal (density H w x r)) μ := by
    have hc := (density_continuous H w x).mono Ioc_subset_Icc_self
    exact (hc.aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal
  apply le_trans (b := ∫⁻ r, ENNReal.ofReal (4 * w.δ) * ENNReal.ofReal (density H w x r) ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact branch_window H w x (Ioc_subset_Icc_self hr)
  rw [lintegral_const_mul'' _ hm]
  apply (mul_le_mul_right (density_lintegral H w x) _).trans
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) w.width_pos.le)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end QM.Coulomb.AC
