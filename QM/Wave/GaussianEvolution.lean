module

public import QM.Wave.FreeDynamics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Exact free Gaussian propagation

Use the cyclic Fourier convention exp(−2πikx), so p = 2πℏ k.
Two Gaussian integrals give a representative with its full complex phase.
Both are applied to integrable representatives of square-integrable states.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform

namespace QM.Wave.FreeParticle

/-- The normalization of a real, centered Gaussian of position width σ. -/
def gaussianNorm (σ : ℝ) : ℝ :=
  1 / Real.sqrt (Real.sqrt Real.pi * (Real.sqrt 2 * σ))

/-- The coefficient of −πk² in the frequency-domain Gaussian. -/
def gaussianScale (σ : ℝ) : ℝ := 4 * Real.pi * σ ^ 2

/-- The constant in front of the frequency-domain Gaussian. -/
def gaussianFactor (σ : ℝ) : ℝ := gaussianNorm σ * Real.sqrt (gaussianScale σ)

def gaussianKernel (z A : ℂ) (x : ℝ) : ℂ :=
  A * Complex.exp (-(Real.pi : ℂ) * z * (x : ℂ) ^ 2)

private theorem integrable_gaussianKernel {z : ℂ} (hz : 0 < z.re) (A : ℂ) :
    Integrable (gaussianKernel z A) := by
  have h : 0 < ((Real.pi : ℂ) * z).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos Real.pi_pos hz
  unfold gaussianKernel
  simpa only [neg_mul] using (integrable_cexp_neg_mul_sq h).const_mul A

private theorem fourier_gaussianKernel {z : ℂ} (hz : 0 < z.re) (A : ℂ) (k : ℝ) :
    𝓕 (gaussianKernel z A) k = A / z ^ (1 / 2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ) / z * (k : ℂ) ^ 2) := by
  let g := fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * z * (x : ℂ) ^ 2)
  have hm : 𝓕 (gaussianKernel z A) k = A * 𝓕 g k := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [gaussianKernel, smul_eq_mul, g]
    rw [mul_left_comm]
  rw [hm]
  unfold g
  rw [congrFun (fourier_gaussian_pi hz) k]
  ring

variable (P : FreeParticle) {σ : ℝ} (hσ : 0 < σ)

include hσ in
theorem gaussianScale_pos : 0 < gaussianScale σ := by
  unfold gaussianScale
  positivity

theorem fourier_gaussian_ae :
    ⇑(fourier (P.gaussian hσ)) =ᵐ[volume]
      gaussianKernel (gaussianScale σ) (gaussianFactor σ) := by
  let b := gaussianScale σ
  have hb : 0 < b := gaussianScale_pos hσ
  have hz : 0 < ((b⁻¹ : ℝ) : ℂ).re := inv_pos.mpr hb
  have he : ⇑(P.gaussian hσ) =ᵐ[volume] gaussianKernel (b⁻¹ : ℝ) (gaussianNorm σ) := by
    refine (P.gaussian_ae hσ).trans (Eventually.of_forall fun x => ?_)
    unfold gaussianKernel gaussianNorm b gaussianScale
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp
  have h₂ := (Lp.memLp (P.gaussian hσ)).ae_eq he
  have he' : P.gaussian hσ = h₂.toLp _ := Lp.ext (he.trans h₂.coeFn_toLp.symm)
  rw [he']
  refine (fourier_integral_ae (integrable_gaussianKernel hz _) h₂).trans ?_
  refine Eventually.of_forall fun k => ?_
  have hs : ((b⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt b : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Real.sqrt_inv, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (inv_nonneg.mpr hb.le), Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [fourier_gaussianKernel hz, hs, div_inv_eq_mul, Complex.ofReal_inv, div_inv_eq_mul,
    gaussianKernel, gaussianFactor, Complex.ofReal_mul]

/-- The frequency-domain width including its imaginary kinetic phase. -/
def complexScale (σ t : ℝ) : ℂ :=
  (gaussianScale σ : ℂ) + ((2 * Real.pi * P.hbar * t / P.mass : ℝ) : ℂ) * Complex.I

theorem complexScale_re (σ t : ℝ) : (P.complexScale σ t).re = gaussianScale σ := by
  simp [complexScale]

theorem complexScale_im (σ t : ℝ) :
    (P.complexScale σ t).im = 2 * Real.pi * P.hbar * t / P.mass := by
  simp [complexScale]

include hσ in
theorem complexScale_pos (t : ℝ) : 0 < (P.complexScale σ t).re := by
  rw [P.complexScale_re]
  exact gaussianScale_pos hσ

/-- The center-zero packet in frequency space at an arbitrary time. -/
theorem propagated_gaussian_fourier (t : ℝ) :
    ⇑(fourier (P.propagator t (P.gaussian hσ))) =ᵐ[volume] fun k : ℝ =>
      (gaussianFactor σ : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * P.complexScale σ t * (k : ℂ) ^ 2) := by
  rw [P.fourier_propagator]
  refine (P.frequencyFlow_ae _ _).trans ?_
  filter_upwards [P.fourier_gaussian_ae hσ] with k hk
  rw [evolve, hk, gaussianKernel, mul_left_comm, phase, ← Complex.exp_add]
  congr 2
  unfold energy momentum complexScale
  have hh := Complex.ofReal_ne_zero.mpr P.hbar_pos.ne'
  have hm := Complex.ofReal_ne_zero.mpr P.mass_pos.ne'
  push_cast
  field_simp
  ring

/-- A centered amplitude with the principal complex square root. -/
def gaussianAmplitude (σ t x : ℝ) : ℂ :=
  (gaussianFactor σ : ℂ) / (P.complexScale σ t) ^ (1 / 2 : ℂ) *
    Complex.exp (-(Real.pi : ℂ) / P.complexScale σ t * (x : ℂ) ^ 2)

theorem propagated_gaussian_ae (t : ℝ) :
    ⇑(P.propagator t (P.gaussian hσ)) =ᵐ[volume] P.gaussianAmplitude σ t := by
  let ψ := P.propagator t (P.gaussian hσ)
  let g := gaussianKernel (P.complexScale σ t) (gaussianFactor σ)
  have hg : ⇑(fourier ψ) =ᵐ[volume] g := P.propagated_gaussian_fourier hσ t
  have h₁ : Integrable g := integrable_gaussianKernel (P.complexScale_pos hσ t) _
  have h₂ := (Lp.memLp _).ae_eq hg
  have he : ψ = fourier.symm (h₂.toLp g) :=
    (fourier.symm_apply_apply ψ).symm.trans (congrArg fourier.symm
      (Lp.ext (hg.trans h₂.coeFn_toLp.symm)))
  change ⇑ψ =ᵐ[volume] _
  rw [he]
  refine (fourierInv_integral_ae h₁ h₂).trans (Eventually.of_forall fun x => ?_)
  rw [Real.fourierInv_eq_fourier_neg]
  unfold g
  rw [fourier_gaussianKernel (P.complexScale_pos hσ t), Complex.ofReal_neg, neg_sq,
    gaussianAmplitude]

/-- Preparation by the symmetric Weyl displacement of a minimum-uncertainty
packet. The real parameters are initial position and physical momentum. -/
def movingGaussian (a p : ℝ) : Hilbert := P.displacement a p (P.gaussian hσ)

theorem norm_movingGaussian (a p : ℝ) : ‖P.movingGaussian hσ a p‖ = 1 := by
  rw [movingGaussian, (P.displacement a p).norm_map, P.norm_gaussian]

/-- Full complex solution for the moving Gaussian on the line. -/
theorem movingGaussian_ae (a p t : ℝ) :
    ⇑(P.propagator t (P.movingGaussian hσ a p)) =ᵐ[volume] fun x =>
      P.centralPhase (p * (x - (a + t * p / P.mass) / 2)) *
        P.gaussianAmplitude σ t (x - (a + t * p / P.mass)) := by
  rw [movingGaussian, P.propagator_displacement]
  refine (P.displacement_ae _ _ _).trans ?_
  filter_upwards [shift_ae (a + t * p / P.mass) (P.propagated_gaussian_ae hσ t)] with x hx
  rw [hx]

/-- Position variance of the freely propagating Gaussian. -/
def gaussianVariance (σ t : ℝ) : ℝ :=
  σ ^ 2 + (t / P.mass * (P.hbar / (2 * σ))) ^ 2

include hσ in
theorem gaussianVariance_pos (t : ℝ) : 0 < P.gaussianVariance σ t :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (sq_nonneg _)

include hσ in
theorem complexScale_normSq (t : ℝ) :
    Complex.normSq (P.complexScale σ t) = (4 * Real.pi * σ) ^ 2 * P.gaussianVariance σ t := by
  rw [Complex.normSq_apply, P.complexScale_re, P.complexScale_im,
    gaussianScale, gaussianVariance]
  have hm := P.mass_pos
  field_simp
  ring

include hσ in
theorem gaussianFactor_fourth :
    (gaussianFactor σ ^ 2) ^ 2 = 8 * Real.pi * σ ^ 2 := by
  rw [gaussianFactor, gaussianNorm, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (gaussianScale_pos hσ).le, mul_pow, div_pow, one_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le, mul_pow, Real.sq_sqrt zero_le_two, gaussianScale]
  have hπ := Real.pi_pos
  field_simp
  ring

private theorem sq_norm_half (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]

private theorem gaussianKernel_norm {A z : ℂ} {v : ℝ} (hv : 0 < v)
    (ha : (‖A‖ ^ 2) ^ 2 = 1 / (2 * Real.pi * v)) (hz : z.re = -1 / (4 * v)) (x : ℝ) :
    ‖A * Complex.exp (z * (x : ℂ) ^ 2)‖ ^ 2 =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) := by
  have hA : ‖A‖ ^ 2 = (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp
    rw [ha, inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [norm_mul, mul_pow, hA, Complex.norm_exp, ← Real.exp_natCast_mul, ← Complex.ofReal_pow,
    mul_comm z, Complex.re_ofReal_mul, hz]
  push_cast
  congr 2
  ring

include hσ in
theorem gaussianAmplitude_norm (t x : ℝ) :
    ‖P.gaussianAmplitude σ t x‖ ^ 2 =
      (Real.sqrt (2 * Real.pi * P.gaussianVariance σ t))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * P.gaussianVariance σ t)) := by
  unfold gaussianAmplitude
  have hv := P.gaussianVariance_pos hσ t
  have hπ := Real.pi_pos
  refine gaussianKernel_norm hv ?_ ?_ x
  · rw [norm_div, div_pow, sq_norm_half, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, gaussianFactor_fourth hσ, Complex.sq_norm, P.complexScale_normSq hσ]
    field_simp
    ring
  · rw [Complex.div_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, zero_div, add_zero, P.complexScale_re, P.complexScale_normSq hσ,
      gaussianScale]
    field_simp

/-- Initial frequency variance in cycles per unit length. -/
def gaussianFrequencyVariance (σ : ℝ) : ℝ := (1 / (4 * Real.pi * σ)) ^ 2

include hσ in
theorem gaussianFrequencyVariance_pos : 0 < gaussianFrequencyVariance σ := by
  unfold gaussianFrequencyVariance
  positivity

include hσ in
theorem gaussianFrequency_norm (k : ℝ) :
    ‖gaussianKernel (gaussianScale σ) (gaussianFactor σ) k‖ ^ 2 =
      (Real.sqrt (2 * Real.pi * gaussianFrequencyVariance σ))⁻¹ *
        Real.exp (-(k ^ 2) / (2 * gaussianFrequencyVariance σ)) := by
  unfold gaussianKernel
  have hπ := Real.pi_pos
  refine gaussianKernel_norm (gaussianFrequencyVariance_pos hσ) ?_ ?_ k
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, gaussianFactor_fourth hσ,
      gaussianFrequencyVariance]
    field_simp
    ring
  · rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re, gaussianScale,
      gaussianFrequencyVariance]
    field_simp

end QM.Wave.FreeParticle
