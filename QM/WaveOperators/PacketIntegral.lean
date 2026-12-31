module

public import QM.WaveOperators.RadialTransform

/-!
# Integrating a family of `L²` representatives

An integrable Hilbert-valued function and a jointly measurable family of
its representatives have the same integral almost everywhere. The null
set for the representatives can depend on the parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace QM.WaveOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem l2_set_integrable (u : Lp ℂ 2 μ) {s : Set X} (hs : μ s < ∞) :
    IntegrableOn u s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
  exact ((Lp.memLp u).restrict s).integrable (by norm_num)

private theorem l2_set_bound (u : Lp ℂ 2 μ) {s : Set X} (hs : MeasurableSet s) (ht : μ s < ∞) :
    (∫ x in s, ‖u x‖ ∂μ) ≤ ‖indicatorConstLp 2 hs ht.ne (1 : ℝ)‖ * ‖u‖ := by
  let v := (Lp.memLp u).norm.toLp _
  have he : (v : X → ℝ) =ᵐ[μ] fun x => ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp
  have hn : ‖v‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with x hx
    rw [hx, norm_norm]
  rw [← integral_congr_ae (ae_restrict_of_ae he),← L2.inner_indicatorConstLp_one hs ht.ne]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

theorem integral_l2_ae [SigmaFinite μ] [SFinite ν] {v : Y → Lp ℂ 2 μ} {f : Y → X → ℂ}
    (hv : Integrable v ν)
    (hf : AEStronglyMeasurable (Function.uncurry f) (ν.prod μ))
    (he : ∀ᵐ y ∂ν, v y =ᵐ[μ] f y) :
    (∫ y, v y ∂ν) =ᵐ[μ] fun x => ∫ y, f y x ∂ν := by
  have hp (s : Set X) (hs : MeasurableSet s) (ht : μ s < ∞) :
      Integrable (Function.uncurry f) (ν.prod (μ.restrict s)) := by
    have hm : AEStronglyMeasurable (Function.uncurry f) (ν.prod (μ.restrict s)) :=
      hf.mono_measure (Measure.prod_mono (le_refl ν) Measure.restrict_le_self)
    refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
    · filter_upwards [he] with y hy
      exact (show Integrable (v y : X → ℂ) (μ.restrict s) from l2_set_integrable (v y) ht).congr
        (ae_restrict_of_ae hy)
    · refine (hv.norm.const_mul ‖indicatorConstLp 2 hs ht.ne (1 : ℝ)‖).mono'
        hm.norm.integral_prod_right' ?_
      filter_upwards [he] with y hy
      change ‖∫ x in s, ‖f y x‖ ∂μ‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_of_eq_of_le (integral_congr_ae ?_) (l2_set_bound (v y) hs ht)
      exact ae_restrict_of_ae (hy.symm.fun_comp norm)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ ht => l2_set_integrable _ ht) (fun s hs ht => (hp s hs ht).integral_prod_right) ?_
  intro s hs ht
  rw [← L2.inner_indicatorConstLp_one hs ht.ne,← integral_inner hv,
    ← integral_integral_swap (hp s hs ht)]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae hy)

end QM.WaveOperators
