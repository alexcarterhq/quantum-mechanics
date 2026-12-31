module

public import QM.WaveOperators.GammaTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier inversion at a positive speed

The singular factor in the rescaled packet integral has an absolutely
integrable Fourier transform even for the s wave. This gives a pointwise
identity at every strictly positive speed, with the `2π` normalization
from the cyclic Fourier convention.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform

namespace QM.WaveOperators.Dollard.Laplace

theorem one_right : (1 : ℂ) ∈ right := by change 0 < (1 : ℂ).re; simp

theorem pole_one_sq (s : ℝ) : ‖pole 1 s‖ ^ 2 = 1 + s^2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [pole, sq]

theorem pole_one_le (s : ℝ) : 1 ≤ ‖pole 1 s‖ := by
  simpa [pole] using re_le_norm (pole 1 s)

theorem pole_abs_le (s : ℝ) : |s| ≤ ‖pole 1 s‖ := by
  simpa [pole] using abs_im_le_norm (pole 1 s)

theorem power_bound (b z : ℂ) :
    ‖z ^ (-b)‖ ≤ Real.exp (Real.pi * |b.im|) / ‖z‖ ^ b.re := by
  refine (norm_cpow_le z (-b)).trans ?_
  rw [neg_re,neg_im,Real.rpow_neg (norm_nonneg _),mul_neg,Real.exp_neg,
    div_inv_eq_mul,mul_comm,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _))))

theorem pole_power_bound {b : ℂ} (hb : 1 ≤ b.re) (s : ℝ) :
    ‖pole 1 s ^ (-(b+1))‖ ≤ Real.exp (Real.pi * |b.im|) * (1+s^2)⁻¹ := by
  refine (power_bound _ _).trans ?_
  rw [add_im,one_im,add_zero,add_re,one_re,← pole_one_sq,← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le
    (sq_pos_of_pos (zero_lt_one.trans_le (pole_one_le s))) ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (pole_one_le s) (by linarith)

theorem gammaPacket_fourier_integrable {b : ℂ} (hb : 1 ≤ b.re) :
    Integrable (𝓕 (gammaPacket b)) := by
  have hb' := zero_lt_one.trans_le hb
  have hc : Continuous (𝓕 (gammaPacket b)) := by
    rw [funext (gammaPacket_fourier hb')]
    exact (Continuous.cpow (f := fun x : ℝ => pole 1 (2 * Real.pi * x)) (g := fun _ => -(b+1))
      (by unfold pole; fun_prop) continuous_const (fun _ => pole_slit one_right _)).mul
        continuous_const
  have hp : 2 * Real.pi ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have h := (integrable_comp_mul_left_iff _ hp).mpr integrable_inv_one_add_sq
  refine ((h.const_mul (Real.exp (Real.pi * |b.im|))).mul_const ‖Gamma (b+1)‖).mono'
    hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [gammaPacket_fourier hb',norm_mul]
    exact mul_le_mul_of_nonneg_right (pole_power_bound hb _) (norm_nonneg _)

theorem gammaPacket_continuousAt {b : ℂ} (hb : 0 < b.re) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (gammaPacket b) v := by
  refine (weight_continuous hb 1).continuousAt.congr ?_
  filter_upwards [lt_mem_nhds hv] with t ht
  exact (indicator_of_mem (show t ∈ Ioi 0 from ht) _).symm

/-- Fourier transform of the scaled pole, in angular frequency. -/
theorem pole_integral {b : ℂ} (hb : 1 ≤ b.re) {v : ℝ} (hv : 0 < v) :
    (∫ s : ℝ, exp (↑(v * s) * I) * pole 1 s ^ (-(b+1))) =
      (↑(2 * Real.pi : ℝ) : ℂ) * ((v : ℂ)^b * exp (-v)) / Gamma (b+1) := by
  have hb' := zero_lt_one.trans_le hb
  have hi := (gammaPacket_integrable hb').fourierInv_fourier_eq
    (gammaPacket_fourier_integrable hb) (gammaPacket_continuousAt hb' hv)
  rw [Real.fourierInv_eq',gammaPacket,indicator_of_mem (show v ∈ Ioi 0 from hv)] at hi
  let g := fun x : ℝ => exp (↑(2 * Real.pi * inner ℝ x v) * I) • 𝓕 (gammaPacket b) x
  have hg : (∫ x, g x) = (v : ℂ)^b * exp (-v) := by
    simpa only [g,gammaPacket,weight,one_mul] using hi
  have hscale := Measure.integral_comp_mul_left g (2 * Real.pi)⁻¹
  rw [inv_inv,abs_of_pos (mul_pos zero_lt_two Real.pi_pos),hg,Complex.real_smul] at hscale
  have hn : Gamma (b+1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re,one_re]; linarith)
  apply (eq_div_iff hn).mpr
  rw [← hscale,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with s
  have hp := Real.pi_pos
  unfold g
  rw [smul_eq_mul,gammaPacket_fourier hb',RCLike.inner_apply,
    show (starRingEnd ℝ) ((2 * Real.pi)⁻¹ * s) = (2 * Real.pi)⁻¹ * s from rfl,
    show 2 * Real.pi * (v * ((2 * Real.pi)⁻¹ * s)) = v*s by field_simp,
    mul_inv_cancel_left₀ (show 2 * Real.pi ≠ 0 from (mul_pos zero_lt_two hp).ne'),mul_assoc]

end QM.WaveOperators.Dollard.Laplace
