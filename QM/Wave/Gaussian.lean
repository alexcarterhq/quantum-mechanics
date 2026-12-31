module

public import QM.Wave.Kinetic
public import QM.Wave.Oscillator

/-!
# Minimum uncertainty Gaussians

The oscillator ground state is normalized. The coordinate and the derivative
each take it to a scalar multiple of the first excited state. Orthogonality
then gives both means, and the two norms give both standard deviations.
The frequency can be chosen so the position width is any specified σ > 0.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open LinearPMap (expectedValue expectedValue_eq_re_inner standardDeviation
  standardDeviation_eq_sqrt_variance variance_eq_norm_sub_sq)
open scoped ComplexInnerProductSpace FourierTransform

namespace QM.Wave

private theorem fourier_of_representative {f : ℝ → ℂ} {ψ : Hilbert}
    (hψ : ⇑ψ =ᵐ[volume] f) (hi : Integrable f) : ⇑(fourier ψ) =ᵐ[volume] 𝓕 f := by
  have h := (Lp.memLp ψ).ae_eq hψ
  have he : ψ = h.toLp f := Lp.ext (hψ.trans h.coeFn_toLp.symm)
  rw [he]
  exact fourier_integral_ae hi h

/-- A differentiable integrable representative with integrable derivative,
both in L², belongs to the momentum domain. -/
theorem FreeParticle.momentum_derivative_graph (P : FreeParticle) {f : ℝ → ℂ}
    {ψ χ : Hilbert} (hψ : ⇑ψ =ᵐ[volume] f) (hχ : ⇑χ =ᵐ[volume] deriv f)
    (hi : Integrable f) (hd : Differentiable ℝ f) (hi' : Integrable (deriv f)) :
    (ψ, (-Complex.I * P.hbar) • χ) ∈ P.momentumOperator.graph := by
  have hf : ⇑(fourier ((-Complex.I * P.hbar) • χ)) =ᵐ[volume]
      fun k => (P.momentum k : ℂ) * fourier ψ k := by
    rw [_root_.map_smul]
    filter_upwards [fourier_of_representative hψ hi, fourier_of_representative hχ hi',
      Lp.coeFn_smul (-Complex.I * P.hbar) (fourier χ)] with k h₁ h₂ h₃
    rw [h₃, Pi.smul_apply, h₂, h₁, Real.fourier_deriv hi hd hi']
    simp only [smul_eq_mul, momentum, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc
      _ = -(Complex.I ^ 2) * (2 * Real.pi * P.hbar * k * 𝓕 f k) := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]
  have hm := P.mem_momentum_domain_iff.mpr ((Lp.memLp _).ae_eq hf)
  apply (LinearPMap.image_iff hm).mp
  apply fourier.injective
  exact Lp.ext (hf.trans (P.fourier_momentum_ae hm).symm)

namespace Oscillator

variable (Q : Oscillator)

abbrev ground : Hilbert := Q.system.modes 0

theorem norm_ground : ‖Q.ground‖ = 1 := Q.system.modes.orthonormal.norm_eq_one 0

def positionWidth : ℝ := Q.reference.ξ * Real.sqrt 2 / 2
def momentumWidth : ℝ := Q.hbar * Real.sqrt 2 / (2 * Q.reference.ξ)

theorem positionWidth_pos : 0 < Q.positionWidth :=
  div_pos (mul_pos Q.reference.ξ_pos (Real.sqrt_pos.mpr zero_lt_two)) zero_lt_two

theorem momentumWidth_pos : 0 < Q.momentumWidth :=
  div_pos (mul_pos Q.hbar_pos (Real.sqrt_pos.mpr zero_lt_two))
    (mul_pos zero_lt_two Q.reference.ξ_pos)

private theorem derivative_mode_zero :
    deriv (Q.mode 0) = ((-Real.sqrt 2 / (2 * Q.reference.ξ) : ℝ) : ℂ) • Q.mode 1 := by
  simp only [mode, QuantumMechanics.OneDimension.HarmonicOscillator.deriv_eigenfunction_zero',
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem coordinate_mode_zero (x : ℝ) :
    (x : ℂ) * Q.mode 0 x = (Q.positionWidth : ℂ) * Q.mode 1 x := by
  have hd := congrFun Q.derivative_mode_zero x
  rw [mode, QuantumMechanics.OneDimension.HarmonicOscillator.deriv_eigenfunction_zero] at hd
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at hd
  have hξ := Complex.ofReal_ne_zero.mpr Q.reference.ξ_ne_zero
  calc
    _ = -(Q.reference.ξ : ℂ) ^ 2 *
        (((-1 : ℂ) / (Q.reference.ξ : ℂ) ^ 2 * x) * Q.reference.eigenfunction 0 x) := by
      unfold mode
      field_simp
    _ = _ := by
      rw [hd]
      simp only [positionWidth, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, mode]
      field_simp

theorem ground_position_graph :
    (Q.ground, (Q.positionWidth : ℂ) • Q.system.modes 1) ∈ position.graph := by
  have he : ⇑((Q.positionWidth : ℂ) • Q.system.modes 1) =ᵐ[volume]
      fun x : ℝ => (id x : ℂ) * Q.ground x := by
    filter_upwards [Lp.coeFn_smul (Q.positionWidth : ℂ) (Q.system.modes 1), Q.mode_ae 1,
      Q.mode_ae 0] with x h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, id_eq, ground, h₃, Q.coordinate_mode_zero]
  have hm : Q.ground ∈ (diagonal id).domain := mem_diagonal_iff.mpr ((Lp.memLp _).ae_eq he)
  exact (LinearPMap.image_iff hm).mp (Lp.ext (he.trans (diagonal_apply_ae _ hm).symm))

theorem ground_momentum_graph :
    (Q.ground, (Complex.I * Q.momentumWidth) • Q.system.modes 1) ∈
      Q.toFreeParticle.momentumOperator.graph := by
  let d := ((-Real.sqrt 2 / (2 * Q.reference.ξ) : ℝ) : ℂ)
  have hd : ⇑(d • Q.system.modes 1) =ᵐ[volume] deriv (Q.mode 0) := by
    rw [Q.derivative_mode_zero]
    filter_upwards [Lp.coeFn_smul d (Q.system.modes 1), Q.mode_ae 1] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, Pi.smul_apply]
  have hi : Integrable (deriv (Q.mode 0)) := by
    rw [Q.derivative_mode_zero]
    exact (Q.reference.eigenfunction_integrable 1).const_mul d
  have h := Q.toFreeParticle.momentum_derivative_graph (Q.mode_ae 0) hd
    (Q.reference.eigenfunction_integrable 0) (Q.differentiable_mode 0) hi
  have hs : (-Complex.I * Q.hbar) * d = Complex.I * Q.momentumWidth := by
    simp only [d, momentumWidth, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  rw [smul_smul, hs] at h
  exact h

theorem ground_mem_position : Q.ground ∈ position.domain :=
  LinearPMap.mem_domain_of_mem_graph Q.ground_position_graph

theorem ground_mem_momentum : Q.ground ∈ Q.toFreeParticle.momentumOperator.domain :=
  LinearPMap.mem_domain_of_mem_graph Q.ground_momentum_graph

private theorem ground_moments {T : Hilbert →ₗ.[ℂ] Hilbert} {c : ℂ}
    (hm : Q.ground ∈ T.domain) (hg : (Q.ground, c • Q.system.modes 1) ∈ T.graph) :
    expectedValue T ⟨_, hm⟩ = 0 ∧ standardDeviation T ⟨_, hm⟩ = ‖c‖ := by
  have he := ((LinearPMap.image_iff hm).mpr hg).symm
  have h₀ : ⟪Q.ground, Q.system.modes 1⟫ = 0 :=
    Q.system.modes.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)
  have hμ : expectedValue T ⟨_, hm⟩ = 0 := by
    rw [expectedValue_eq_re_inner, he, inner_smul_right]
    simp [h₀]
  refine ⟨hμ, ?_⟩
  rw [standardDeviation_eq_sqrt_variance, variance_eq_norm_sub_sq, hμ, he]
  simp [norm_smul, Q.system.modes.orthonormal.norm_eq_one, Real.sqrt_sq (norm_nonneg _)]

theorem ground_position_mean : expectedValue position ⟨_, Q.ground_mem_position⟩ = 0 :=
  (Q.ground_moments Q.ground_mem_position Q.ground_position_graph).1

theorem ground_momentum_mean :
    expectedValue Q.toFreeParticle.momentumOperator ⟨_, Q.ground_mem_momentum⟩ = 0 :=
  (Q.ground_moments Q.ground_mem_momentum Q.ground_momentum_graph).1

theorem ground_position_sd :
    standardDeviation position ⟨_, Q.ground_mem_position⟩ = Q.positionWidth := by
  rw [(Q.ground_moments Q.ground_mem_position Q.ground_position_graph).2,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Q.positionWidth_pos]

theorem ground_momentum_sd :
    standardDeviation Q.toFreeParticle.momentumOperator ⟨_, Q.ground_mem_momentum⟩ =
      Q.momentumWidth := by
  rw [(Q.ground_moments Q.ground_mem_momentum Q.ground_momentum_graph).2,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Q.momentumWidth_pos]

/-- The ground state attains the uncertainty lower bound. -/
theorem ground_uncertainty :
    standardDeviation position ⟨_, Q.ground_mem_position⟩ *
      standardDeviation Q.toFreeParticle.momentumOperator ⟨_, Q.ground_mem_momentum⟩ =
      Q.hbar / 2 := by
  rw [Q.ground_position_sd, Q.ground_momentum_sd, positionWidth, momentumWidth]
  have hξ := Q.reference.ξ_pos
  calc
    _ = Q.hbar * Real.sqrt 2 ^ 2 / 4 := by
      field_simp
      ring
    _ = _ := by rw [Real.sq_sqrt zero_le_two]; ring

end Oscillator

namespace FreeParticle

variable (P : FreeParticle) {σ : ℝ} (hσ : 0 < σ)

/-- Fix the physical particle and prescribe the position standard deviation. -/
def gaussianModel : Oscillator where
  toFreeParticle := P
  omega := P.hbar / (2 * P.mass * σ ^ 2)
  omega_pos := div_pos P.hbar_pos (mul_pos (mul_pos zero_lt_two P.mass_pos) (sq_pos_of_pos hσ))

abbrev gaussian : Hilbert := (P.gaussianModel hσ).ground

theorem norm_gaussian : ‖P.gaussian hσ‖ = 1 := (P.gaussianModel hσ).norm_ground

theorem gaussian_length : (P.gaussianModel hσ).reference.ξ = Real.sqrt 2 * σ := by
  apply (sq_eq_sq₀ (P.gaussianModel hσ).reference.ξ_pos.le (by positivity)).mp
  rw [Oscillator.length_sq, mul_pow, Real.sq_sqrt zero_le_two]
  dsimp only [gaussianModel]
  have hh := P.hbar_pos
  have hm := P.mass_pos
  field_simp

/-- The normalized Gaussian with variance σ², as an ordinary function a.e. -/
theorem gaussian_ae :
    ⇑(P.gaussian hσ) =ᵐ[volume] fun x : ℝ =>
      ((1 / Real.sqrt (Real.sqrt Real.pi * (Real.sqrt 2 * σ)) : ℝ) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 / (4 * (σ : ℂ) ^ 2)) := by
  refine ((P.gaussianModel hσ).mode_ae 0).trans ?_
  rw [Oscillator.mode, QuantumMechanics.OneDimension.HarmonicOscillator.eigenfunction_zero,
    P.gaussian_length hσ]
  filter_upwards with x
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, mul_pow, hs]
  ring_nf

theorem gaussian_position_sd :
    standardDeviation position ⟨P.gaussian hσ, (P.gaussianModel hσ).ground_mem_position⟩ = σ := by
  rw [Oscillator.ground_position_sd, Oscillator.positionWidth, P.gaussian_length hσ]
  calc
    _ = (Real.sqrt 2) ^ 2 * σ / 2 := by ring
    _ = _ := by rw [Real.sq_sqrt zero_le_two]; ring

theorem gaussian_momentum_sd :
    standardDeviation P.momentumOperator
      ⟨P.gaussian hσ, (P.gaussianModel hσ).ground_mem_momentum⟩ = P.hbar / (2 * σ) := by
  have h := (P.gaussianModel hσ).ground_uncertainty
  rw [P.gaussian_position_sd hσ] at h
  rw [eq_div_iff (mul_pos zero_lt_two hσ).ne']
  change σ * standardDeviation P.momentumOperator
    ⟨P.gaussian hσ, (P.gaussianModel hσ).ground_mem_momentum⟩ = P.hbar / 2 at h
  linarith

theorem gaussian_uncertainty :
    standardDeviation position ⟨P.gaussian hσ, (P.gaussianModel hσ).ground_mem_position⟩ *
      standardDeviation P.momentumOperator
        ⟨P.gaussian hσ, (P.gaussianModel hσ).ground_mem_momentum⟩ = P.hbar / 2 :=
  (P.gaussianModel hσ).ground_uncertainty

end FreeParticle
end QM.Wave
