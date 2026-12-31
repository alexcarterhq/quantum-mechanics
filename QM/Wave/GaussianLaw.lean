module

public import QM.Wave.GaussianEvolution
public import QM.Wave.FreeEnergy
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exact probability laws for a moving free Gaussian

The detector measures coincide with Mathlib's normal distributions.
The free-space calculation uses positive physical constants, an arbitrary
initial width and arbitrary phase-space center. The packet does not have
an initial quadratic phase.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace QM.Wave

/-- For every probability measure, minimization over reference points
agrees with the extended variance of the identity random variable. This
includes infinite second moments. -/
theorem distributionVariance_eq_evariance (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    distributionVariance μ = evariance id μ := by
  unfold distributionVariance
  refine le_antisymm ?_ (le_iInf fun a => ?_)
  · rw [evariance_eq_lintegral_ofReal]
    exact iInf_le _ (∫ x, id x ∂μ)
  · by_cases ha : quadraticMoment μ a = ⊤
    · rw [ha]
      exact le_top
    have hi := (quadraticMoment_finite_iff μ a).mp ha
    have h : MemLp id 2 μ := (memLp_two_iff_integrable_sq
      measurable_id.aestronglyMeasurable).mpr hi
    have hs : MemLp (fun x : ℝ => x - a) 2 μ := h.sub (memLp_const a)
    have hi' := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs
    rw [← ofReal_variance h, quadraticMoment,
      ← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← variance_sub_const h.aestronglyMeasurable a]
    simp only [id_eq, variance_eq_sub hs]
    exact sub_le_self _ (sq_nonneg _)

/-- The variance of a Gaussian, including the zero-width limit measure. -/
theorem distributionVariance_gaussianReal (a : ℝ) (v : ℝ≥0) :
    distributionVariance (gaussianReal a v) = ENNReal.ofReal v := by
  rw [distributionVariance_eq_evariance,
    ← ofReal_variance (memLp_id_gaussianReal' 2 (by norm_num)), variance_id_gaussianReal]

namespace FreeParticle

variable (P : FreeParticle) {σ : ℝ} (hσ : 0 < σ)

/-- The position measurement has the classical center and a time-dependent
variance. Equality of measures covers all Borel detector regions. -/
theorem movingGaussian_position_law (a p t : ℝ) :
    born (P.propagator t (P.movingGaussian hσ a p)) =
      gaussianReal (a + t * p / P.mass)
        (NNReal.mk (P.gaussianVariance σ t) (P.gaussianVariance_pos hσ t).le) := by
  have hv : NNReal.mk (P.gaussianVariance σ t) (P.gaussianVariance_pos hσ t).le ≠ 0 :=
    ne_of_gt (show (0 : ℝ) < P.gaussianVariance σ t from P.gaussianVariance_pos hσ t)
  rw [born_congr (P.movingGaussian_ae hσ a p t), gaussianReal_of_var_ne_zero _ hv, born]
  apply withDensity_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [norm_mul, P.norm_centralPhase, one_mul, P.gaussianAmplitude_norm hσ]
  rfl

theorem gaussian_frequency_law :
    born (fourier (P.gaussian hσ)) =
      gaussianReal 0
        (NNReal.mk (gaussianFrequencyVariance σ) (gaussianFrequencyVariance_pos hσ).le) := by
  have hv : NNReal.mk (gaussianFrequencyVariance σ) (gaussianFrequencyVariance_pos hσ).le ≠ 0 :=
    ne_of_gt (show (0 : ℝ) < gaussianFrequencyVariance σ from gaussianFrequencyVariance_pos hσ)
  rw [born_congr (P.fourier_gaussian_ae hσ), gaussianReal_of_var_ne_zero _ hv, born]
  apply withDensity_congr_ae
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [gaussianFrequency_norm hσ, gaussianPDF, gaussianPDFReal, sub_zero]
  rfl

/-- A physical boost shifts the mean momentum by p. The width ℏ/(2σ)
is independent of translation and time. -/
theorem movingGaussian_momentum_law (a p t : ℝ) :
    P.measureMomentum (P.propagator t (P.movingGaussian hσ a p)) =
      gaussianReal p (NNReal.mk ((P.hbar / (2 * σ)) ^ 2) (sq_nonneg _)) := by
  let v := NNReal.mk (gaussianFrequencyVariance σ) (gaussianFrequencyVariance_pos hσ).le
  rw [P.measureMomentum_propagator, movingGaussian, P.measureMomentum_displacement,
    measureMomentum, momentumLaw, P.gaussian_frequency_law hσ]
  change ((gaussianReal 0 v).map (fun k => 2 * Real.pi * P.hbar * k)).map (· + p) = _
  rw [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
  congr 1
  apply NNReal.eq
  change (2 * Real.pi * P.hbar) ^ 2 * gaussianFrequencyVariance σ =
    (P.hbar / (2 * σ)) ^ 2
  unfold gaussianFrequencyVariance
  have hπ := Real.pi_pos
  field_simp
  ring

theorem movingGaussian_position_mean (a p t : ℝ) :
    (∫ x, x ∂born (P.propagator t (P.movingGaussian hσ a p))) = a + t * p / P.mass := by
  rw [P.movingGaussian_position_law, integral_id_gaussianReal]

theorem movingGaussian_momentum_mean (a p t : ℝ) :
    (∫ q, q ∂P.measureMomentum (P.propagator t (P.movingGaussian hσ a p))) = p := by
  rw [P.movingGaussian_momentum_law, integral_id_gaussianReal]

/-- Exact ballistic spreading, expressed using the measured variance. -/
theorem movingGaussian_position_variance (a p t : ℝ) :
    distributionVariance (born (P.propagator t (P.movingGaussian hσ a p))) =
      ENNReal.ofReal (σ ^ 2 + (t * P.hbar / (2 * P.mass * σ)) ^ 2) := by
  rw [P.movingGaussian_position_law, distributionVariance_gaussianReal, NNReal.coe_mk,
    gaussianVariance]
  ring_nf

theorem movingGaussian_momentum_variance (a p t : ℝ) :
    distributionVariance (P.measureMomentum (P.propagator t (P.movingGaussian hσ a p))) =
      ENNReal.ofReal ((P.hbar / (2 * σ)) ^ 2) := by
  rw [P.movingGaussian_momentum_law, distributionVariance_gaussianReal]
  rfl

/-- The kinetic-energy law is a pushforward of the shifted normal momentum law. -/
theorem movingGaussian_energy_law (a p t : ℝ) :
    P.measureEnergy (P.propagator t (P.movingGaussian hσ a p)) =
      (gaussianReal p (NNReal.mk ((P.hbar / (2 * σ)) ^ 2) (sq_nonneg _))).map
        (fun q => q ^ 2 / (2 * P.mass)) := by
  rw [P.energy_measure_of_momentum, P.movingGaussian_momentum_law]

/-- Mean kinetic energy includes the contribution of momentum spread. -/
theorem movingGaussian_energy_mean (a p t : ℝ) :
    (∫ E, E ∂P.measureEnergy (P.propagator t (P.movingGaussian hσ a p))) =
      (p ^ 2 + (P.hbar / (2 * σ)) ^ 2) / (2 * P.mass) := by
  let v := NNReal.mk ((P.hbar / (2 * σ)) ^ 2) (sq_nonneg _)
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := p) (v := v) 2 (by norm_num))
  rw [variance_id_gaussianReal] at h
  change (v : ℝ) = (∫ q, q ^ 2 ∂gaussianReal p v) - (∫ q, q ∂gaussianReal p v) ^ 2 at h
  rw [integral_id_gaussianReal] at h
  rw [P.movingGaussian_energy_law, integral_map (by fun_prop) (by fun_prop), integral_div]
  exact congrArg (· / (2 * P.mass)) ((eq_add_of_sub_eq' h.symm))

theorem movingGaussian_mem_hamiltonian (a p t : ℝ) :
    P.propagator t (P.movingGaussian hσ a p) ∈ P.hamiltonian.op.domain := by
  rw [P.mem_hamiltonian_iff_momentum_fourth, P.movingGaussian_momentum_law]
  have h := memLp_id_gaussianReal' (μ := p)
    (v := NNReal.mk ((P.hbar / (2 * σ)) ^ 2) (sq_nonneg _))
    ((4 : ℕ) : ℝ≥0∞) (by norm_num)
  simpa only [id_eq, Real.norm_eq_abs, (show Even 4 by decide).pow_abs] using
    h.integrable_norm_pow (by decide)

/-- The explicit amplitude represents a norm-differentiable strong solution
of the Schrödinger equation for all real times. -/
theorem movingGaussian_solution (a p : ℝ) :
    Spectral.IsSolution P.actionScale P.hamiltonian.op
      (fun t => P.propagator t (P.movingGaussian hσ a p)) := by
  have hm := P.movingGaussian_mem_hamiltonian hσ a p 0
  rw [P.propagator_zero] at hm
  simp_rw [← P.hamiltonian_evolve]
  exact ⟨Spectral.preserves_domain P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op
    P.actionScale ⟨_, hm⟩, Spectral.derivative P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op
      P.actionScale ⟨_, hm⟩⟩

/-- Shift the instant of minimum width to τ. The parameters a and p
refer to the phase-space center at this instant. -/
def focusingPacket (τ a p : ℝ) : Hilbert :=
  P.propagator (-τ) (P.movingGaussian hσ a p)

theorem norm_focusingPacket (τ a p : ℝ) : ‖P.focusingPacket hσ τ a p‖ = 1 := by
  rw [focusingPacket, (P.propagator (-τ)).norm_map, P.norm_movingGaussian]

theorem focusingPacket_variance (τ a p t : ℝ) :
    distributionVariance (born (P.propagator t (P.focusingPacket hσ τ a p))) =
      ENNReal.ofReal (σ ^ 2 + ((t - τ) * P.hbar / (2 * P.mass * σ)) ^ 2) := by
  rw [focusingPacket, ← P.propagator_add, ← sub_eq_add_neg, P.movingGaussian_position_variance]

/-- A packet focusing halfway between measurements with the right waist
attains the two-time uncertainty bound. -/
theorem focusingPacket_saturates (s t a p : ℝ)
    (hw : σ ^ 2 = |(t - s) * P.hbar / (4 * P.mass)|) :
    let ψ := P.focusingPacket hσ ((s + t) / 2) a p
    distributionVariance (born (P.propagator s ψ)) *
      distributionVariance (born (P.propagator t ψ)) =
        ENNReal.ofReal (((t - s) * P.hbar / (2 * P.mass)) ^ 2) := by
  let q := (t - s) * P.hbar / (4 * P.mass)
  have hq : (q / σ) ^ 2 = σ ^ 2 := by
    rw [div_pow, ← sq_abs q, show |q| = σ ^ 2 from hw.symm]
    field_simp
  have hs : (s - (s + t) / 2) * P.hbar / (2 * P.mass * σ) = -(q / σ) := by
    unfold q
    ring
  have ht : (t - (s + t) / 2) * P.hbar / (2 * P.mass * σ) = q / σ := by
    unfold q
    ring
  dsimp only
  rw [P.focusingPacket_variance, P.focusingPacket_variance, hs, ht, neg_sq, hq,
    ← ENNReal.ofReal_mul (by positivity), ← sq, ← two_mul, mul_pow, hw, sq_abs]
  ring_nf

/-- Sharpness for every distinct pair of preparation times. -/
theorem two_time_uncertainty_sharp {s t : ℝ} (hst : s ≠ t) :
    ∃ ψ : Hilbert, ‖ψ‖ = 1 ∧
      distributionVariance (born (P.propagator s ψ)) *
        distributionVariance (born (P.propagator t ψ)) =
          ENNReal.ofReal (((t - s) * P.hbar / (2 * P.mass)) ^ 2) := by
  have hq : 0 < |(t - s) * P.hbar / (4 * P.mass)| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hst.symm) P.hbar_pos.ne')
      (mul_ne_zero (by norm_num) P.mass_pos.ne'))
  have hw := Real.sqrt_pos.mpr hq
  exact ⟨_, P.norm_focusingPacket hw ((s + t) / 2) 0 0,
    P.focusingPacket_saturates hw s t 0 0 (Real.sq_sqrt hq.le)⟩

end FreeParticle

end QM.Wave
