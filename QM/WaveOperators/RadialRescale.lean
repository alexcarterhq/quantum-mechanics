module

public import QM.WaveOperators.RadialKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact scaled packet integral

The compensating phase includes the inverse Dollard term in the free
representation. In the interacting representation the kinetic phase
alone suffices. The transformed integrals share the same slow phase.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics Constants Complex
open scoped Topology

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (d : Direction) (W : Band) (k : ℝ) (l : ℕ)
local notation "σ" => signum d
local notation "a" => kineticCoeff A

def compensation (t ρ : ℝ) : ℂ :=
  oscillate (σ * (a / ℏ.val * ρ ^ 2 * t + (sommerfeld A ρ - charge A k ρ) * Real.log t))

def slow (t ρ s : ℝ) : ℂ :=
  oscillate (radialSpeed A ρ * s - σ * a / ℏ.val * s ^ 2 / t +
    σ * ((sommerfeld A ρ - sommerfeld A (point d t ρ s)) * Real.log t))

theorem phase_cancel {t : ℝ} (ht : 0 < t) (ρ s : ℝ) :
    compensation A d k t ρ * wavePhase A d t (point d t ρ s) *
      oscillate (σ * charge A k ρ * Real.log t) = slow A d t ρ s := by
  rw [compensation,wavePhase,← oscillate_add,← oscillate_add,slow]
  have hh := ℏ.2
  congr 1
  unfold point radialSpeed
  cases d <;> simp only [signum,Direction.time] <;> field_simp <;> ring

def scaled (t ρ s : ℝ) : ℂ :=
  let p := point d t ρ s
  let z := exponent d t p
  (W.val p : ℂ) * slow A d t ρ s * numerator A k l z *
    pole z (-(σ * ρ)) ^ (-(farIndex A d k l ρ + 1)) *
    pole 1 s ^ (-(nearIndex A d k l ρ + 1))

theorem scaled_measurable (t ρ : ℝ) : Measurable (scaled A d W k l t ρ) := by
  have hw := W.continuous.measurable
  have hm := sommerfeld_measurable A
  unfold scaled slow numerator pole exponent oscillate point
  fun_prop

theorem scaled_eq {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (s : ℝ) :
    scaled A d W k l t ρ s =
      (t : ℂ)⁻¹ * (compensation A d k t ρ *
        (prepare A d W l t (point d t ρ s) *
          ratio A k l (exponent d t (point d t ρ s)) ρ)) := by
  have hn : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [prepare,ratio_signed A d k l (exponent_right d ht _) hρ,
    scale_near A d k l ht,scaled,← phase_cancel A d k ht]
  rw [show (t : ℂ)^(l+2) = (t : ℂ)^(l+1) * t from pow_succ _ _]
  field_simp

theorem point_substitution {t : ℝ} (ht : 0 < t) (ρ : ℝ) (g : ℝ → ℂ) :
    (∫ s, g (point d t ρ s)) = (t : ℂ) * ∫ p, g p := by
  have h := Measure.integral_comp_mul_left (fun x => g (ρ-x)) (σ / t)
  have hs : |(σ/t)⁻¹| = t := by
    rw [inv_div,abs_div,signum_abs,abs_of_pos ht,div_one]
  rw [integral_sub_left_eq_self,hs,Complex.real_smul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with s
  congr 1
  unfold point
  ring

theorem scaled_integral {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    (∫ s, scaled A d W k l t ρ s) =
      compensation A d k t ρ * integralRatio A d W k l t ρ := by
  simp_rw [scaled_eq A d W k l ht hρ]
  let f := fun p => prepare A d W l t p * ratio A k l (exponent d t p) ρ
  change (∫ s, (t : ℂ)⁻¹ * (compensation A d k t ρ * f (point d t ρ s))) = _
  rw [integral_const_mul,integral_const_mul,point_substitution d ht]
  rw [mul_left_comm,inv_mul_cancel_left₀ (ofReal_ne_zero.mpr ht.ne')]
  rfl

theorem point_tendsto (ρ s : ℝ) :
    Tendsto (fun t => point d t ρ s) atTop (𝓝 ρ) := by
  simpa only [point,sub_zero,id_eq] using
    (tendsto_const_nhds (x := ρ)).sub
      ((tendsto_const_nhds (x := σ * s)).div_atTop tendsto_id)

theorem phase_tendsto {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    Tendsto (fun t => (sommerfeld A ρ - sommerfeld A (point d t ρ s)) * Real.log t)
      atTop (𝓝 0) := by
  have hc := point_tendsto d ρ s
  have hh : Tendsto (fun t => Real.log t / t) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop
      1 0 1 one_ne_zero
  have ha := kineticCoeff_pos A
  have ht := ((hh.const_mul (A.k * σ * s)).div
    (hc.const_mul (2 * a * ρ)) (by positivity))
  rw [mul_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [hc.eventually (lt_mem_nhds hρ),eventually_gt_atTop (0 : ℝ)] with t hp h
  simp only [Pi.div_apply, sommerfeld]
  field_simp
  unfold point
  field_simp
  ring

theorem slow_tendsto {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    Tendsto (fun t => slow A d t ρ s) atTop (𝓝 (oscillate (radialSpeed A ρ * s))) := by
  have ht := ((tendsto_const_nhds (x := radialSpeed A ρ * s)).sub
    ((tendsto_const_nhds (x := σ * a / ℏ.val * s^2)).div_atTop tendsto_id)).add
      ((phase_tendsto A d hρ s).const_mul σ)
  rw [sub_zero,mul_zero,add_zero] at ht
  exact (show Continuous oscillate by unfold oscillate; fun_prop).continuousAt.tendsto.comp ht

end QM.WaveOperators.Dollard.Laplace
