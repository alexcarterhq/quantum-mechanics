module

public import QM.WaveOperators.RadialTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Laplace transform of the Gamma density

Analytic continuation of the real-scale Gamma integral to the open
right half-plane. The exponential estimates apply on each smaller
right half-plane.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform

namespace QM.WaveOperators.Dollard.Laplace

def weight (b z : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ b * exp (-(z * t))

theorem weight_continuous {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    Continuous (weight b z) := by
  have h : Continuous (fun t : ℝ => (t : ℂ) ^ b) :=
    continuous_iff_continuousAt.mpr fun t => continuousAt_ofReal_cpow_const t b (.inl hb)
  exact h.mul (by fun_prop)

theorem weight_norm (b z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖weight b z t‖ = t ^ b.re * Real.exp (-z.re * t) := by
  rw [weight,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,norm_exp]
  simp [neg_mul]

theorem gamma_bound {r c : ℝ} (hr : -1 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-c * t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hr zero_lt_one hc

theorem weight_integrable {b z : ℂ} (hb : 0 < b.re) (hz : 0 < z.re) :
    IntegrableOn (weight b z) (Ioi 0) := by
  refine (gamma_bound ((neg_one_lt_zero).trans hb) hz).mono'
    (weight_continuous hb z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact (weight_norm b z ht).le

theorem weight_analytic {b : ℂ} (hb : 0 < b.re) :
    AnalyticOnNhd ℂ (fun z => ∫ t in Ioi 0, weight b z t) right := by
  refine DifferentiableOn.analyticOnNhd ?_ right_open
  intro z hz
  let c := z.re / 2
  have hc : 0 < c := half_pos hz
  have hs : {w : ℂ | c < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz)
  let g := fun w t => weight b w t * (-(t : ℂ))
  have hg (w : ℂ) : Continuous (g w) := (weight_continuous hb w).mul (by fun_prop)
  have hD (t : ℝ) (w : ℂ) : HasDerivAt (fun u => weight b u t) (g w t) w := by
    have hd := (((hasDerivAt_id' w).mul_const (t : ℂ)).neg.cexp.const_mul ((t : ℂ)^b))
    simp only [one_mul,Pi.neg_apply] at hd
    simpa only [weight,g,mul_assoc] using hd
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w : ℂ, c < w.re →
      ‖g w t‖ ≤ t ^ (b.re + 1) * Real.exp (-c * t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht w hw
    change 0 < t at ht
    rw [show g w t = _ from rfl,norm_mul,weight_norm b w ht,norm_neg,norm_real,
      Real.norm_eq_abs,abs_of_pos ht,Real.rpow_add ht,Real.rpow_one,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le)) (by positivity)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := weight b) (F' := g) hs
    (Eventually.of_forall fun w => (weight_continuous hb w).aestronglyMeasurable)
    (weight_integrable hb hz) (hg z).aestronglyMeasurable hbound
    (gamma_bound (by linarith : -1 < b.re + 1) hc)
    (Eventually.of_forall fun t w _ => hD t w)
  exact hi.2.differentiableAt.differentiableWithinAt

theorem gamma_transform {b z : ℂ} (hb : 0 < b.re) (hz : 0 < z.re) :
    (∫ t in Ioi 0, weight b z t) = z ^ (-(b+1)) * Gamma (b+1) := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (-(b+1)) * Gamma (b+1)) right := by
    refine DifferentiableOn.analyticOnNhd ?_ right_open
    intro w hw
    have hs : w ∈ slitPlane := Or.inl hw
    exact (((hasDerivAt_id' w).cpow_const hs).mul_const _).differentiableAt.differentiableWithinAt
  refine right_identity (weight_analytic hb) ha ?_ hz
  intro x hx
  have hb' : 0 < (b+1).re := by simp only [add_re,one_re]; linarith
  have he := integral_cpow_mul_exp_neg_mul_Ioi hb' hx
  have hne : (x : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hx.le]
    exact Real.pi_pos.ne
  rw [add_sub_cancel_right,one_div,inv_cpow _ _ hne,← cpow_neg] at he
  exact he

def gammaPacket (b : ℂ) : ℝ → ℂ := (Ioi 0).indicator (weight b 1)

theorem gammaPacket_integrable {b : ℂ} (hb : 0 < b.re) : Integrable (gammaPacket b) :=
  (weight_integrable hb (z := 1) (by simp)).integrable_indicator measurableSet_Ioi

theorem gammaPacket_fourier {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    𝓕 (gammaPacket b) x = pole 1 (2 * Real.pi * x) ^ (-(b+1)) * Gamma (b+1) := by
  rw [Real.fourier_eq',← gamma_transform hb (by simp [pole]),← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : 0 < t
  · simp only [gammaPacket,indicator_of_mem (show t ∈ Ioi 0 from h),smul_eq_mul,weight,
      RCLike.inner_apply, show (starRingEnd ℝ) t = t from rfl]
    rw [mul_left_comm,← exp_add]
    congr 2
    unfold pole
    push_cast
    ring
  · simp [gammaPacket,h]

end QM.WaveOperators.Dollard.Laplace
