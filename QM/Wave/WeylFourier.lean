module

public import QM.Wave.Weyl
public import QM.Wave.Detection
public import QM.Wave.Plancherel

/-!
# Phase-space displacements, Fourier duality and free motion

We use the Fourier integral on the dense integrable subspace and continuity
to establish the transform identities for every L² vector. Free motion sends
a displacement (a, p) to (a + tp/m, p), with no restriction on the energy
moments of the initial state.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real SchwartzMap
open scoped FourierTransform

namespace QM.Wave

private theorem fourier_of_ae {ψ : Hilbert} {f : ℝ → ℂ}
    (he : ψ =ᵐ[volume] f) (hi : Integrable f) : fourier ψ =ᵐ[volume] 𝓕 f := by
  have h₂ := (Lp.memLp ψ).ae_eq he
  have hv : ψ = h₂.toLp f := by
    apply Lp.ext
    exact he.trans h₂.coeFn_toLp.symm
  rw [hv]
  exact fourier_integral_ae hi h₂

private theorem eq_of_integrable {S T : Hilbert → Hilbert}
    (hS : Continuous S) (hT : Continuous T)
    (he : ∀ ψ : Hilbert, Integrable (⇑ψ) → S ψ = T ψ) (ψ : Hilbert) : S ψ = T ψ := by
  let D : 𝓢(ℝ, ℂ) →L[ℝ] Hilbert := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)
  have hd : DenseRange D := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on (p := fun v => S v = T v) ψ (isClosed_eq hS hT) fun f => ?_
  exact he (f.toLp 2) (f.integrable.congr (f.coeFn_toLp two_ne_zero volume).symm)

namespace FreeParticle

variable (P : FreeParticle)

/-- Active translation in position is a negative phase in frequency. -/
theorem fourier_translation_integral (a : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    𝓕 (fun x => f (x - a)) k = P.centralPhase (P.momentum (-a) * k) * 𝓕 f k := by
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) f (-a)) k
  change 𝓕 (fun x => f (x + -a)) k = Real.fourierChar (inner ℝ (-a) k) • 𝓕 f k at he
  simp only [sub_eq_add_neg, he, Circle.smul_def, Real.fourierChar_apply, Real.inner_apply,
    smul_eq_mul, centralPhase]
  have hh := P.hbar_pos.ne'
  rw [show P.momentum (-a) * k / P.hbar = 2 * π * (-a * k) by
    unfold momentum
    field_simp]

/-- Multiplying by the boost phase shifts cyclic frequency by p/(2πℏ). -/
theorem fourier_boost_integral (p : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    𝓕 (fun x => P.centralPhase (p * x) * f x) k = 𝓕 f (k - P.frequencyShift p) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul, centralPhase]
  have hh := P.hbar_pos.ne'
  have hπ := Real.pi_ne_zero
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show -2 * π * x * k + p * x / P.hbar = -2 * π * x * (k - P.frequencyShift p) by
      unfold frequencyShift
      field_simp
      ring]

theorem fourier_translation (a : ℝ) (ψ : Hilbert) :
    fourier (translation a ψ) = P.boost (P.momentum (-a)) (fourier ψ) := by
  refine eq_of_integrable (fourier.continuous.comp (translation a).continuous)
    ((P.boost (P.momentum (-a))).continuous.comp fourier.continuous) ?_ ψ
  intro v hv
  apply Lp.ext
  have hi := (measurePreserving_sub_right volume a).integrable_comp_of_integrable hv
  refine (fourier_of_ae (translation_ae a v) hi).trans ?_
  refine EventuallyEq.trans ?_ (P.boost_ae_of_ae _ (fourier_of_ae (ψ := v) EventuallyEq.rfl hv)).symm
  exact Eventually.of_forall (P.fourier_translation_integral a v)

theorem fourier_boost (p : ℝ) (ψ : Hilbert) :
    fourier (P.boost p ψ) = translation (P.frequencyShift p) (fourier ψ) := by
  refine eq_of_integrable (fourier.continuous.comp (P.boost p).continuous)
    ((translation (P.frequencyShift p)).continuous.comp fourier.continuous) ?_ ψ
  intro v hv
  apply Lp.ext
  have hi : Integrable (fun x => P.centralPhase (p * x) * v x) :=
    hv.mono (P.boost_memLp p v).aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  refine (fourier_of_ae (P.boost_ae p v) hi).trans ?_
  refine EventuallyEq.trans ?_ (translation_ae_of_ae _ (fourier_of_ae (ψ := v) EventuallyEq.rfl hv)).symm
  exact Eventually.of_forall (P.fourier_boost_integral p v)

/-- Fourier transformation sends a phase-space displacement to its dual. -/
theorem fourier_displacement (a p : ℝ) (ψ : Hilbert) :
    fourier (P.displacement a p ψ) = P.dualDisplacement a p (fourier ψ) := by
  rw [displacement_apply, P.fourier_translation, P.fourier_boost, P.fourier_translation]
  apply Lp.ext
  refine (P.boost_ae_of_ae _ (translation_ae_of_ae _ (P.boost_ae _ _))).trans ?_
  refine EventuallyEq.trans ?_ (P.dualDisplacement_ae a p (fourier ψ)).symm
  refine Eventually.of_forall fun k => ?_
  have hphase : P.momentum (-(a / 2)) * k +
      P.momentum (-(a / 2)) * (k - P.frequencyShift p) =
      -a * (P.momentum k - p / 2) := by
    calc
      _ = -a * (P.momentum k - P.momentum (P.frequencyShift p) / 2) := by
        unfold momentum
        ring
      _ = _ := by rw [momentum_frequencyShift]
  simp only [← mul_assoc, ← centralPhase_add, hphase]

theorem measureMomentum_displacement (a p : ℝ) (ψ : Hilbert) :
    P.measureMomentum (P.displacement a p ψ) =
      (P.measureMomentum ψ).map (fun r => r + p) := by
  rw [measureMomentum, fourier_displacement, momentumLaw_dualDisplacement, measureMomentum]

theorem measureMomentum_boost (p : ℝ) (ψ : Hilbert) :
    P.measureMomentum (P.boost p ψ) = (P.measureMomentum ψ).map (fun r => r + p) := by
  simpa using P.measureMomentum_displacement 0 p ψ

theorem measureMomentum_translation (a : ℝ) (ψ : Hilbert) :
    P.measureMomentum (translation a ψ) = P.measureMomentum ψ := by
  rw [measureMomentum, P.fourier_translation, momentumLaw, born_boost]
  rfl

/-- The accepted part of the wave transforms covariantly under a displacement
when the momentum detector is shifted by the applied momentum kick. -/
theorem displacement_momentum_projection (a p : ℝ) (ψ : Hilbert) {s : Set ℝ}
    (hs : MeasurableSet s) :
    P.momentumProjection (hs.preimage (measurePreserving_sub_right
      (volume : Measure ℝ) p).measurable) (P.displacement a p ψ) =
    P.displacement a p (P.momentumProjection hs ψ) := by
  apply fourier.injective
  rw [fourier_momentumProjection, fourier_displacement, fourier_displacement,
    fourier_momentumProjection]
  exact P.dualDisplacement_momentum_window a p _ hs

theorem displacement_momentum_event (a p : ℝ) (ψ : Hilbert) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (P.measureMomentum (P.displacement a p ψ)).real ((fun r => r - p) ⁻¹' s) =
      (P.measureMomentum ψ).real s := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) p
  have hs' := (measurePreserving_sub_right (volume : Measure ℝ) p).measurable hs
  rw [measureMomentum_displacement, Measure.real, Measure.map_apply hm.measurable hs']
  simp only [← preimage_comp, Function.comp_def, add_sub_cancel_right]
  rfl

/-- Galilean covariance of the free unitary group. The mass-dependent drift
is exact for all Hilbert vectors and both signs of time. -/
theorem propagator_displacement (t a p : ℝ) (ψ : Hilbert) :
    P.propagator t (P.displacement a p ψ) =
      P.displacement (a + t * p / P.mass) p (P.propagator t ψ) := by
  apply fourier.injective
  rw [fourier_propagator, fourier_displacement, frequencyFlow_dualDisplacement,
    fourier_displacement, fourier_propagator]

theorem propagator_translation (t a : ℝ) (ψ : Hilbert) :
    P.propagator t (translation a ψ) = translation a (P.propagator t ψ) := by
  simpa using P.propagator_displacement t a 0 ψ

theorem propagator_boost (t p : ℝ) (ψ : Hilbert) :
    P.propagator t (P.boost p ψ) =
      P.displacement (t * p / P.mass) p (P.propagator t ψ) := by
  simpa using P.propagator_displacement t 0 p ψ

/-- A position detector with the classical drift measures the same probability
as a fixed detector on the evolving unshifted wave. -/
theorem moving_position_event (t a p : ℝ) (ψ : Hilbert) {s : Set ℝ} (hs : MeasurableSet s) :
    (born (P.propagator t (P.displacement a p ψ))).real
      ((fun x => x - (a + t * p / P.mass)) ⁻¹' s) = (born (P.propagator t ψ)).real s := by
  rw [propagator_displacement, displacement_position_event _ _ _ _ hs]

/-- The half-band prediction shifts with the kick and is independent of the
initial position displacement and the elapsed time. -/
theorem displaced_packet_lower_half {K : ℝ} (hK : 0 < K) (t a p : ℝ) :
    (P.measureMomentum (P.propagator t (P.displacement a p (packet K)))).real
      (Icc p (π * P.hbar * K + p)) = 1 / 2 := by
  have hs : (fun r => r - p) ⁻¹' Icc 0 (π * P.hbar * K) = Icc p (π * P.hbar * K + p) := by
    ext r
    simp only [mem_preimage, mem_Icc, sub_nonneg, sub_le_iff_le_add]
  rw [measureMomentum_propagator, ← hs, displacement_momentum_event _ _ _ _ measurableSet_Icc]
  simpa using P.packet_lower_half hK 0

end FreeParticle
end QM.Wave

end
