module

public import QM.Wave.TranslationDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Momentum and local absolute continuity

The operator is defined on exactly the classes having a representative
absolutely continuous on every bounded interval with square-integrable
derivative. All equalities involving derivatives of these representatives
are almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace QM.Wave

/-- Absolute continuity on every compact interval of the line. -/
def LocallyAC (f : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, AbsolutelyContinuousOnInterval f a b

theorem primitive_locallyAC (v : Hilbert) (c : ℂ) :
    LocallyAC (fun x => c + primitive v x) := by
  intro a b
  have hi := intervalIntegrable_state v a b
  have hr : IntervalIntegrable (fun x => (v x).re) volume a b := ⟨hi.1.re, hi.2.re⟩
  have hm : IntervalIntegrable (fun x => (v x).im) volume a b := ⟨hi.1.im, hi.2.im⟩
  have hr' := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hr.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have hm' := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hm.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have hC : AbsolutelyContinuousOnInterval (fun _ => c + primitive v a) a b :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  refine (hC.add (hr'.add (hm'.const_smul Complex.I))).congr ?_
  intro x _
  change c + primitive v a +
    (((∫ y in a..x, Complex.reCLM (v y) : ℝ) : ℂ) +
      Complex.I * ((∫ y in a..x, Complex.imCLM (v y) : ℝ) : ℂ)) = c + primitive v x
  rw [Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_state v a x),
    Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_state v a x),
    Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im,
    ← primitive_sub, add_assoc, add_sub_cancel]

theorem LocallyAC.ae_differentiable {f : ℝ → ℂ} (hf : LocallyAC f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := by
  have hd : ∀ᵐ x : ℝ ∂volume, ∀ n : ℕ, x ∈ uIcc (-(n : ℝ)) n → DifferentiableAt ℝ f x :=
    ae_all_iff.mpr fun n =>
      (hf _ _).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [hd] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  apply hx n
  rw [uIcc_of_le (by linarith [abs_nonneg x])]
  exact ⟨(abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩

theorem LocallyAC.eq_primitive {f : ℝ → ℂ} {v : Hilbert}
    (hf : LocallyAC f) (hv : ⇑v =ᵐ[volume] deriv f) (x : ℝ) :
    f x = f 0 + primitive v x := by
  have hV : AbsolutelyContinuousOnInterval (fun y => f y - (0 + primitive v y)) 0 x :=
    (hf 0 x).sub (primitive_locallyAC v 0 0 x)
  have hd : ∀ᵐ y ∂volume, y ∈ uIcc (0 : ℝ) x →
      HasDerivAt (fun y => f y - (0 + primitive v y)) 0 y := by
    filter_upwards [hf.ae_differentiable, primitive_hasDerivAt v, hv] with y hy hz he _
    have h := hy.hasDerivAt.sub (hz.const_add 0)
    rwa [he, sub_self] at h
  obtain ⟨c, hc⟩ := hV.const_of_ae_hasDerivAt_zero hd
  have he := (hc x right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm
  simpa [primitive, sub_eq_iff_eq_add] using he

theorem translation_derivative_iff_regular (ψ v : Hilbert) :
    HasDerivAt (fun r => translation (-r) ψ) v 0 ↔
      ∃ f : ℝ → ℂ, ⇑ψ =ᵐ[volume] f ∧ LocallyAC f ∧ ⇑v =ᵐ[volume] deriv f := by
  rw [translation_derivative_iff_primitive]
  constructor
  · rintro ⟨c, h⟩
    refine ⟨_, h, primitive_locallyAC v c, ?_⟩
    filter_upwards [primitive_hasDerivAt v] with x hx
    exact (hx.const_add c).deriv.symm
  · rintro ⟨f, h, hf, hv⟩
    exact ⟨f 0, h.trans (Eventually.of_forall (hf.eq_primitive hv))⟩

namespace FreeParticle

variable (P : FreeParticle)

/-- The momentum graph in position space using ordinary derivatives. -/
theorem momentum_graph_iff_regular (ψ χ : Hilbert) :
    (ψ, χ) ∈ P.momentumOperator.graph ↔
      ∃ f : ℝ → ℂ, ⇑ψ =ᵐ[volume] f ∧ LocallyAC f ∧
        ⇑χ =ᵐ[volume] fun x => (-Complex.I * P.hbar) * deriv f x := by
  rw [P.momentum_graph_iff_spatial_derivative, translation_derivative_iff_regular]
  have hs : (-Complex.I * P.hbar) * (Complex.I / P.hbar) = 1 := by
    have hh := Complex.ofReal_ne_zero.mpr P.hbar_pos.ne'
    field_simp
    simp
  apply exists_congr
  intro f
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hv
    filter_upwards [hv, Lp.coeFn_smul (Complex.I / P.hbar) χ] with x hx he
    rw [← hx, he, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hs, one_mul]
  · intro hv
    filter_upwards [hv, Lp.coeFn_smul (Complex.I / P.hbar) χ] with x hx he
    rw [he, Pi.smul_apply, smul_eq_mul, hx, mul_left_comm, ← mul_assoc, hs, one_mul]

theorem momentum_domain_iff_regular (ψ : Hilbert) :
    ψ ∈ P.momentumOperator.domain ↔
      ∃ f : ℝ → ℂ, ⇑ψ =ᵐ[volume] f ∧ LocallyAC f ∧ MemLp (deriv f) 2 volume := by
  constructor
  · intro hψ
    obtain ⟨f, hf, ha, hv⟩ := (translation_derivative_iff_regular _ _).mp
      ((P.momentum_graph_iff_spatial_derivative ψ _).mp ((LinearPMap.image_iff hψ).mp rfl))
    exact ⟨f, hf, ha, (Lp.memLp _).ae_eq hv⟩
  · rintro ⟨f, hf, ha, hd⟩
    have hi := hd.const_mul (-Complex.I * P.hbar)
    exact LinearPMap.mem_domain_of_mem_graph ((P.momentum_graph_iff_regular ψ
      (hi.toLp _)).mpr ⟨f, hf, ha, hi.coeFn_toLp⟩)

end FreeParticle
end QM.Wave
