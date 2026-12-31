module

public import QM.Coulomb.AC.Contour
public import QM.Coulomb.AC.Inverse

/-!
# Positive boundary values and a bound uniform in the width
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Set Complex
open scoped ENNReal

def weight (r : ℝ) := (r-1) * (9/8-r)

theorem weight_nonneg {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (9/8)) : 0 ≤ weight r :=
  mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)

theorem weight_pos {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) (9/8)) : 0 < weight r :=
  mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)

variable (H : HydrogenAtom 3) (w : Window) (x : X)

def density (r : ℝ) : ℝ := (weighted (responsePair H w x) r).im

theorem density_eq {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (9/8)) :
    density H w x r = weight r * (w.δ * ‖solve H w r x‖ ^ 2) := by
  rw [density, weighted, show ((r:ℂ) - 1) * (9/8 - r) = (weight r : ℂ) by
    simp [weight], im_ofReal_mul, pair_real H w hr x]

theorem density_nonneg {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (9/8)) :
    0 ≤ density H w x r := by
  rw [density_eq H w x hr]
  exact mul_nonneg (weight_nonneg hr) (mul_nonneg w.width_pos.le (sq_nonneg _))

theorem edge_continuous :
    ContinuousOn (fun r : ℝ => weighted (responsePair H w x) r) (Icc (1:ℝ) (9/8)) :=
  fun _ hr => ((weighted_differentiable (pair_differentiable H w (box_real hr) x)).continuousAt.comp
    continuous_ofReal.continuousAt).continuousWithinAt

theorem density_continuous : ContinuousOn (density H w x) (Icc (1:ℝ) (9/8)) :=
  continuous_im.comp_continuousOn (edge_continuous H w x)

theorem density_integral :
    ∫ r in Ioc (1:ℝ) (9/8), density H w x r ≤ 3/2 / w.E * ‖x‖ ^ 2 := by
  have hi : IntervalIntegrable (fun r : ℝ => weighted (responsePair H w x) r)
      volume 1 (9/8) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 9/8)]
      exact edge_continuous H w x)
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 9/8)]
  change (∫ r : ℝ in (1:ℝ)..(9/8), imCLM (weighted (responsePair H w x) r)) ≤ _
  rw [imCLM.intervalIntegral_comp_comm hi]
  apply (im_le_norm _).trans
  apply (contour_bound (fun _ hs => pair_differentiable H w hs x)
    (fun _ hs => pair_transverse H w hs x)).trans
  exact le_of_eq (by ring)

theorem density_lintegral :
    ∫⁻ r in Ioc (1:ℝ) (9/8), ENNReal.ofReal (density H w x r) ≤
      ENNReal.ofReal (3/2 / w.E * ‖x‖ ^ 2) := by
  have hi : IntegrableOn (density H w x) (Ioc (1:ℝ) (9/8)) :=
    (density_continuous H w x).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (1:ℝ) (9/8))] density H w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact density_nonneg H w x (Ioc_subset_Icc_self hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact ENNReal.ofReal_le_ofReal (density_integral H w x)

end QM.Coulomb.AC
