module

public import QM.WaveOperators.RadialMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact large-time scalar limit

After cancelling the long-range phase, pointwise convergence and
the two-pole bound permit dominated convergence. Fourier inversion
evaluates the surviving pole and determines the Gamma factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics Constants Complex
open scoped Topology

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (d : Direction) (W : Band) (k : ℝ) (l : ℕ)
local notation "σ" => signum d

def sample (ρ : ℝ) : ℂ :=
  (W.val ρ : ℂ) * (↑(2 * Real.pi : ℝ) : ℂ) * exp (-(radialSpeed A ρ : ℂ))

def residue (ρ : ℝ) : ℂ :=
  edge d ρ ^ (-(farIndex A d k l ρ)) *
    (radialSpeed A ρ : ℂ) ^ nearIndex A d k l ρ / Gamma (nearIndex A d k l ρ)

theorem sample_ne {ρ : ℝ} (hw : W.val ρ ≠ 0) : sample A W ρ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hw)
    (ofReal_ne_zero.mpr (mul_pos zero_lt_two Real.pi_pos).ne')) (exp_ne_zero _)

theorem residue_ne {ρ : ℝ} (hρ : 0 < ρ) : residue A d k l ρ ≠ 0 := by
  refine div_ne_zero (mul_ne_zero ?_ ?_)
    (Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le (nearIndex_pos A d k l ρ)))
  · exact cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (edge_slit d hρ)))
  · exact cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (radialSpeed_pos A hρ).ne'))

theorem exponent_tendsto (ρ s : ℝ) :
    Tendsto (fun t => exponent d t (point d t ρ s)) atTop (𝓝 (-I * (↑(σ * ρ) : ℂ))) := by
  have h := (continuous_ofReal.tendsto _).comp
    ((point_tendsto d ρ s).const_mul σ)
  have ht := ((continuous_ofReal.tendsto _).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))).sub (h.const_mul I)
  rw [ofReal_zero,zero_sub,← neg_mul] at ht
  exact ht

theorem far_tendsto (ρ s : ℝ) :
    Tendsto (fun t => pole (exponent d t (point d t ρ s)) (-(σ * ρ))) atTop
      (𝓝 (edge d ρ)) := by
  simp_rw [pole_far]
  have ht := (((continuous_ofReal.tendsto _).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul_const (pole 1 s)).add_const (edge d ρ)
  rw [ofReal_zero,zero_mul,zero_add] at ht
  exact ht

def limiting (ρ s : ℝ) : ℂ :=
  ((W.val ρ : ℂ) * nearIndex A d k l ρ * edge d ρ ^ (-farIndex A d k l ρ)) *
    (oscillate (radialSpeed A ρ * s) * pole 1 s ^ (-(nearIndex A d k l ρ + 1)))

theorem scaled_tendsto {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    Tendsto (fun t => scaled A d W k l t ρ s) atTop (𝓝 (limiting A d W k l ρ s)) := by
  have he := (continuous_ofReal.comp W.continuous).continuousAt.tendsto.comp (point_tendsto d ρ s)
  have hn := (show Continuous (numerator A k l) by unfold numerator; fun_prop).continuousAt.tendsto.comp
    (exponent_tendsto d ρ s)
  have hf := (far_tendsto d ρ s).cpow
    (tendsto_const_nhds (x := -(farIndex A d k l ρ + 1))) (edge_slit d hρ)
  have ht := ((((he.mul (slow_tendsto A d hρ s)).mul hn).mul hf).mul_const
    (pole 1 s ^ (-(nearIndex A d k l ρ + 1))))
  have hz := slitPlane_ne_zero (edge_slit d hρ)
  have hpow : edge d ρ ^ (-(farIndex A d k l ρ + 1)) =
      edge d ρ ^ (-farIndex A d k l ρ) / edge d ρ := by
    rw [neg_add,← sub_eq_add_neg,cpow_sub _ _ hz,cpow_one]
  rw [edge_numerator A d k l hρ,hpow] at ht
  refine ht.mono_right (le_of_eq ?_)
  congr 1
  unfold limiting
  simp only [Function.comp_apply]
  field_simp

theorem integral_limiting {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ s, limiting A d W k l ρ s) = sample A W ρ * residue A d k l ρ := by
  have hn : nearIndex A d k l ρ ≠ 0 := by
    have h := zero_lt_one.trans_le (nearIndex_pos A d k l ρ)
    exact fun hz => h.ne' (by rw [hz,zero_re])
  unfold limiting oscillate
  rw [integral_const_mul, pole_integral (nearIndex_pos A d k l ρ) (radialSpeed_pos A hρ),
    Gamma_add_one _ hn,sample,residue]
  field_simp

theorem compensated_limit {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t => compensation A d k t ρ * integralRatio A d W k l t ρ) atTop
      (𝓝 (sample A W ρ * residue A d k l ρ)) := by
  rw [← integral_limiting A d W k l hρ]
  have ht : Tendsto (fun t => ∫ s, scaled A d W k l t ρ s) atTop
      (𝓝 (∫ s, limiting A d W k l ρ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (envelope A W k l ρ)
      (Eventually.of_forall fun t => (scaled_measurable A d W k l t ρ).aestronglyMeasurable)
      ?_ (envelope_integrable A W k l ρ)
      (Eventually.of_forall fun s => scaled_tendsto A d W k l hρ s)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact Eventually.of_forall (scaled_bound A d W k l ht hρ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using scaled_integral A d W k l ht hρ

end QM.WaveOperators.Dollard.Laplace
