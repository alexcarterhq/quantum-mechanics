module

public import QM.Wave.SpectralBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Translation derivatives and primitives on the line

A vector v is the strong derivative of x ↦ ψ(·+x) at zero exactly when ψ
is represented by a constant plus the primitive of v. The proof uses
bounded interval integrals to probe the translation group. No point
evaluation of an L² class is assumed continuous.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ComplexInnerProductSpace

namespace QM.Wave

/-- Continuous primitive, based at zero, of an L² function on the line. -/
def primitive (v : Hilbert) (x : ℝ) : ℂ := ∫ y in (0 : ℝ)..x, v y

theorem intervalIntegrable_state (v : Hilbert) (a b : ℝ) :
    IntervalIntegrable (⇑v) volume a b :=
  intervalIntegrable_iff.mpr ((((Lp.memLp v).locallyIntegrable
    (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem primitive_continuous (v : Hilbert) : Continuous (primitive v) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_state v) 0

theorem primitive_hasDerivAt (v : Hilbert) :
    ∀ᵐ x ∂volume, HasDerivAt (primitive v) (v x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral ((Lp.memLp v).locallyIntegrable (by norm_num))]
    with x hx
  exact hx 0

theorem primitive_sub (v : Hilbert) (a b : ℝ) :
    primitive v b - primitive v a = ∫ x in a..b, v x := by
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_state v 0 a)
    (intervalIntegrable_state v a b), add_sub_cancel_left]

private def probeInterval (b : ℝ) : Hilbert :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := b))
    measure_Ioc_lt_top.ne (1 : ℂ) -
  indicatorConstLp 2 (measurableSet_Ioc (a := b) (b := (0 : ℝ)))
    measure_Ioc_lt_top.ne (1 : ℂ)

private theorem interval_inner (b : ℝ) (ψ : Hilbert) :
    ⟪probeInterval b, ψ⟫ = primitive ψ b := by
  rw [probeInterval, inner_sub_left, L2.inner_indicatorConstLp_one,
    L2.inner_indicatorConstLp_one]
  rfl

private theorem interval_ext {ψ φ : Hilbert}
    (h : ∀ b, ⟪probeInterval b, ψ⟫ = ⟪probeInterval b, φ⟫) : ψ = φ := by
  have he : primitive ψ = primitive φ := funext fun b =>
    (interval_inner b ψ).symm.trans ((h b).trans (interval_inner b φ))
  apply Lp.ext
  filter_upwards [primitive_hasDerivAt ψ, primitive_hasDerivAt φ] with x hx hy
  rw [he] at hx
  exact hx.unique hy

private theorem interval_translation (b x : ℝ) (ψ : Hilbert) :
    ⟪probeInterval b, translation (-x) ψ⟫ = primitive ψ (x + b) - primitive ψ x := by
  rw [interval_inner, primitive_sub]
  refine (intervalIntegral.integral_congr_ae (g := fun y => ψ (y - -x)) ?_).trans ?_
  · filter_upwards [translation_ae (-x) ψ] with y hy _
    exact hy
  · rw [intervalIntegral.integral_comp_sub_right]
    simp [add_comm]

private theorem interval_translation_derivative {ψ : Hilbert} {f : ℝ → ℂ} (b x : ℝ)
    (hx : HasDerivAt (primitive ψ) (f x) x) (hy : HasDerivAt (primitive ψ) (f (x + b)) (x + b)) :
    HasDerivAt (fun r => ⟪probeInterval b, translation (-r) ψ⟫) (f (x + b) - f x) x := by
  simp_rw [interval_translation]
  exact (HasDerivAt.comp_add_const x b hy).sub hx

private theorem translation_derivative_at {ψ v : Hilbert}
    (h : HasDerivAt (fun r => translation (-r) ψ) v 0) (x : ℝ) :
    HasDerivAt (fun r => translation (-r) ψ) (translation (-x) v) x := by
  have h₀ : HasDerivAt (fun r => translation (-r) ψ) v (x - x) := by rwa [sub_self]
  let A := (translation (-x)).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : HasDerivAt (fun r => translation (-(r - x)) ψ) v x := HasDerivAt.comp_sub_const x x h₀
  have h' : HasDerivAt (fun r => translation (-x) (translation (-(r - x)) ψ))
      (translation (-x) v) x := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hd
  simpa only [← translation_add, show ∀ r : ℝ, -x + -(r - x) = -r from fun r => by ring] using h'

private theorem increments_ae {ψ v : Hilbert}
    (h : HasDerivAt (fun r => translation (-r) ψ) v 0) (b : ℝ) :
    ∀ᵐ x ∂volume, ψ (x + b) - primitive v (x + b) = ψ x - primitive v x := by
  have hd := primitive_hasDerivAt ψ
  filter_upwards [hd, (measurePreserving_add_right volume b).quasiMeasurePreserving.ae hd]
    with x hx hy
  have h₁ := interval_translation_derivative (f := ⇑ψ) b x hx hy
  have h₂ : HasDerivAt (fun r => ⟪probeInterval b, translation (-r) ψ⟫)
      ⟪probeInterval b, translation (-x) v⟫ x :=
    ((innerSL ℂ (probeInterval b)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
      (translation_derivative_at h x)
  have he := h₁.unique h₂
  rw [interval_translation] at he
  exact sub_eq_sub_iff_sub_eq_sub.mp he

/-- A strongly differentiable translation orbit yields a continuous
representative and its a.e. derivative. -/
theorem primitive_of_translation_derivative {ψ v : Hilbert}
    (h : HasDerivAt (fun r => translation (-r) ψ) v 0) :
    ∃ c : ℂ, ⇑ψ =ᵐ[volume] fun x => c + primitive v x := by
  let f : ℝ → ℂ := fun x => ψ x - primitive v x
  have hm : Measurable f := (Lp.stronglyMeasurable ψ).measurable.sub
    (primitive_continuous v).measurable
  have he : ∀ᵐ x ∂volume, ∀ᵐ b ∂volume, f (x + b) = f x := by
    apply (Measure.ae_ae_comm (p := fun b x => f (x + b) = f x)
      (measurableSet_eq_fun (hm.comp (measurable_snd.add measurable_fst))
        (hm.comp measurable_snd))).mp
    exact Eventually.of_forall (increments_ae h)
  obtain ⟨x, hx⟩ := he.exists
  refine ⟨f x, ?_⟩
  filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hx] with y hy
  change f (x + (y - x)) = f x at hy
  rw [add_sub_cancel] at hy
  exact sub_eq_iff_eq_add.mp hy

theorem primitive_derivative_of_rep {ψ : Hilbert} {f : ℝ → ℂ}
    (he : ⇑ψ =ᵐ[volume] f) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive ψ) (f x) x := by
  have h : primitive ψ = fun r => ∫ y in (0 : ℝ)..r, f y := by
    funext r
    exact intervalIntegral.integral_congr_ae (he.mono fun y hy _ => hy)
  rw [h]
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The vector version of the fundamental theorem for translations
follows by taking inner products with signed interval indicators. -/
theorem translation_integral_of_primitive {ψ v : Hilbert} {c : ℂ}
    (he : ⇑ψ =ᵐ[volume] fun x => c + primitive v x) (t : ℝ) :
    translation (-t) ψ = ψ + ∫ r in (0 : ℝ)..t, translation (-r) v := by
  apply interval_ext
  intro b
  let L := innerSL ℂ (probeInterval b)
  have hv : Continuous (fun r => translation (-r) v) :=
    (translation_continuous v).comp continuous_neg
  have hd := primitive_derivative_of_rep he (continuous_const.add (primitive_continuous v))
  have hf (x : ℝ) : HasDerivAt (fun r => L (translation (-r) ψ))
      (L (translation (-x) v)) x := by
    have h := interval_translation_derivative (f := fun r => c + primitive v r) b x
      (hd x) (hd (x + b))
    rw [add_sub_add_left_eq_sub, ← interval_translation] at h
    exact h
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => hf x) ((L.continuous.comp hv).intervalIntegrable 0 t)
  change L (translation (-t) ψ) = L (ψ + _)
  rw [map_add, ← L.intervalIntegral_comp_comm (hv.intervalIntegrable 0 t)]
  simp only [neg_zero, translation_zero] at hI
  exact (add_eq_of_eq_sub' hI).symm

/-- The generator domain of spatial shifts is exactly the set of
primitives with an L² derivative. -/
theorem translation_derivative_iff_primitive (ψ v : Hilbert) :
    HasDerivAt (fun r => translation (-r) ψ) v 0 ↔
      ∃ c : ℂ, ⇑ψ =ᵐ[volume] fun x => c + primitive v x := by
  refine ⟨primitive_of_translation_derivative, ?_⟩
  rintro ⟨c, hc⟩
  have hv : Continuous (fun r => translation (-r) v) :=
    (translation_continuous v).comp continuous_neg
  have hd := (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 0)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add ψ
  simp only [neg_zero, translation_zero] at hd
  simp_rw [translation_integral_of_primitive hc]
  exact hd

namespace FreeParticle

variable (P : FreeParticle)

/-- Spatial differentiation is positive translation of the argument, so
its generator is +iP/ℏ. -/
theorem momentum_graph_iff_spatial_derivative (ψ χ : Hilbert) :
    (ψ, χ) ∈ P.momentumOperator.graph ↔
      HasDerivAt (fun r => translation (-r) ψ) ((Complex.I / P.hbar) • χ) 0 := by
  have he {v : Hilbert} :
      HasDerivAt (fun r => translation r ψ) ((-Complex.I / P.hbar) • v) 0 ↔
        HasDerivAt (fun r => translation (-r) ψ) ((Complex.I / P.hbar) • v) 0 := by
    constructor
    · intro h
      have hd := HasDerivAt.comp_const_sub 0 0 (by rwa [sub_self] :
        HasDerivAt (fun r => translation r ψ) ((-Complex.I / P.hbar) • v) (0 - 0))
      simpa only [zero_sub, neg_div, neg_smul, neg_neg] using hd
    · intro h
      have hd := HasDerivAt.comp_const_sub 0 0 (by rwa [sub_self] :
        HasDerivAt (fun r => translation (-r) ψ) ((Complex.I / P.hbar) • v) (0 - 0))
      simpa only [zero_sub, neg_div, neg_smul, neg_neg] using hd
  rw [← he]
  constructor
  · intro hg
    have hp := LinearPMap.mem_domain_of_mem_graph hg
    rw [(LinearPMap.image_iff hp).mpr hg]
    exact P.translation_derivative_zero hp
  · intro h
    have hp := (P.momentum_domain_iff_translation ψ 0).mpr h.differentiableAt
    apply (LinearPMap.image_iff hp).mp
    exact smul_right_injective Hilbert (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr P.hbar_pos.ne')) (h.unique (P.translation_derivative_zero hp))

theorem momentum_graph_iff_primitive (ψ χ : Hilbert) :
    (ψ, χ) ∈ P.momentumOperator.graph ↔
      ∃ c : ℂ, ⇑ψ =ᵐ[volume] fun x => c + primitive ((Complex.I / P.hbar) • χ) x :=
  (P.momentum_graph_iff_spatial_derivative ψ χ).trans (translation_derivative_iff_primitive _ _)

end FreeParticle

end QM.Wave
