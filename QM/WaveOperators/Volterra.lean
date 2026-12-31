module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-!
# An integrable forward-convolution estimate

A finite-time truncation controls the integral of a nonnegative solution of
a Volterra inequality without assuming the desired integrability at infinity.
The strict smallness threshold is the total mass of the forward kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace QM.WaveOperators

theorem volterra_integrable {f g K : ℝ → ℝ} {c : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf₀ : ∀ t, 0 ≤ f t)
    (hg : Continuous g) (hg₀ : ∀ t, 0 ≤ g t)
    (hK : IntegrableOn K (Ioi 0)) (hK₀ : ∀ t, 0 ≤ K t)
    (hsmall : (∫ t in Ioi (0 : ℝ), K t) < c)
    (h : ∀ t : ℝ, 0 < t → c * g t ≤ f t + ∫ s in (0 : ℝ)..t, g s * K (t - s)) :
    IntegrableOn g (Ioi 0) := by
  let C := (∫ t in Ioi (0 : ℝ), f t) / (c - ∫ t in Ioi (0 : ℝ), K t)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0 (b := id)
    (fun t => hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  let y := (Iic T).indicator g
  have hset : Iic T ∩ Ioi 0 = Ioc 0 T := by ext; simp [and_comm]
  have hy : IntegrableOn y (Ioi 0) := by
    unfold y IntegrableOn
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, hset]
    exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hy₀ (t : ℝ) : 0 ≤ y t := indicator_nonneg (fun u _ => hg₀ u) _
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi := (integrable_posConvolution hy hK L).integrableOn (s := Ioi 0)
  have hb (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      c * y t ≤ f t + posConvolution y K L volume t := by
    rw [posConvolution, indicator_of_mem ht]
    change c * y t ≤ f t + ∫ u in (0 : ℝ)..t, y u * K (t - u)
    by_cases hle : t ≤ T
    · have he : (∫ u in (0 : ℝ)..t, y u * K (t - u)) =
          ∫ u in (0 : ℝ)..t, g u * K (t - u) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (le_of_lt ht)]
        intro u hu
        dsimp only
        rw [show y u = g u from indicator_of_mem (mem_Iic.mpr (hu.2.trans hle)) _]
      rw [he, show y t = g t from indicator_of_mem (mem_Iic.mpr hle) _]
      exact h t ht
    · rw [show y t = 0 from indicator_of_notMem (mt mem_Iic.mp hle) _, mul_zero]
      exact add_nonneg (hf₀ t) (intervalIntegral.integral_nonneg (le_of_lt ht)
        (fun u _ => mul_nonneg (hy₀ u) (hK₀ _)))
  have hint := setIntegral_mono_on (hy.const_mul c) (hf.add hi) measurableSet_Ioi hb
  have he : (∫ t in Ioi (0 : ℝ), posConvolution y K L volume t) =
      (∫ t in Ioi (0 : ℝ), y t) * (∫ t in Ioi (0 : ℝ), K t) := by
    rw [posConvolution, setIntegral_indicator measurableSet_Ioi, inter_self]
    exact integral_posConvolution hy hK L
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add hf hi, he] at hint
  have hyC : (∫ t in Ioi (0 : ℝ), y t) ≤ C := by
    unfold C
    rw [le_div_iff₀ (sub_pos.mpr hsmall)]
    linarith
  rw [show id T = T from rfl, intervalIntegral.integral_of_le hT.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (hg₀ _)]
  unfold y at hyC
  rw [setIntegral_indicator measurableSet_Iic, inter_comm, hset] at hyC
  exact hyC

end QM.WaveOperators
