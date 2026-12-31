module

public import QM.WaveOperators.Gaussian
import Mathlib.Tactic.Ring

/-!
# Exact Gaussian propagation and dispersion

The physical free propagator acts on the translated packet by replacing
its positive real frequency width with a complex width. Taking absolute
values gives a position-uniform `|t|^(-n/2)` bound in dimension `n`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform InnerProductSpace

namespace QM.WaveOperators.Particle

open Gaussian

variable (P : Particle) {n : ℕ} {ρ : ℝ}

/-- Imaginary spreading rate, equal to `2π²ℏ/m`. -/
def rate : ℝ := P.scale / P.h.val

theorem rate_pos : 0 < P.rate := div_pos P.scale_pos P.h.2

/-- Complex frequency width after physical time `t`. -/
def width (ρ t : ℝ) : ℂ := (ρ : ℂ) + ((P.rate * t : ℝ) : ℂ) * Complex.I

@[simp] theorem width_re (ρ t : ℝ) : (P.width ρ t).re = ρ := by simp [width]
@[simp] theorem width_im (ρ t : ℝ) : (P.width ρ t).im = P.rate * t := by simp [width]

theorem width_norm_le (ρ t : ℝ) : P.rate * |t| ≤ ‖P.width ρ t‖ := by
  simpa only [width_im, abs_mul, abs_of_pos P.rate_pos] using Complex.abs_im_le_norm (P.width ρ t)

theorem phase_profile (ρ t : ℝ) (p ξ : Space n) :
    phase P.h t (P.energy ξ) * profile ρ p ξ =
      Complex.exp (-P.width ρ t * (‖ξ‖ : ℂ) ^ 2 +
        2 * (π : ℂ) * Complex.I * (⟪-p, ξ⟫_ℝ : ℂ)) := by
  rw [phase, profile, ← Complex.exp_add]
  congr 1
  unfold width rate energy
  push_cast
  ring

/-- A concrete representative retaining the full complex phase. -/
def packetAmplitude (ρ t : ℝ) (p x : Space n) : ℂ :=
  ((π : ℂ) / P.width ρ t) ^ ((n : ℂ) / 2) *
    Complex.exp (-(π : ℂ) ^ 2 * (‖x - p‖ : ℂ) ^ 2 / P.width ρ t)

theorem packet_evolution (hρ : 0 < ρ) (p : Space n) (t : ℝ) :
    (P.reference n).U t (packet hρ p) =ᵐ[volume] P.packetAmplitude ρ t p := by
  have hu : fourierUnitary n (packet hρ p) =ᵐ[volume] profile ρ p := by
    rw [packet_frequency]
    exact frequency_ae _ _
  refine (P.free_integral t _ (integrable_profile hρ p) hu).trans ?_
  refine Eventually.of_forall fun x => ?_
  have hw : 0 < (P.width ρ t).re := by rwa [width_re]
  simp only [P.phase_profile, Real.fourierInv_eq_fourier_neg,
    fourier_gaussian_innerProductSpace' hw, Space.finrank_eq_dim, packetAmplitude,
    neg_sub_neg]

private theorem gaussian_factor_le (hρ : 0 < ρ) (t r : ℝ) :
    ‖Complex.exp (-(π : ℂ) ^ 2 * (r : ℂ) ^ 2 / P.width ρ t)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero, width_re]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) hρ.le)
    (Complex.normSq_nonneg _)

theorem packetAmplitude_norm_le (hρ : 0 < ρ) (t : ℝ) (p x : Space n) :
    ‖P.packetAmplitude ρ t p x‖ ≤ (π / ‖P.width ρ t‖) ^ ((n : ℝ) / 2) := by
  rw [packetAmplitude, norm_mul,
    show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, norm_div, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  exact mul_le_of_le_one_right (by positivity) (P.gaussian_factor_le hρ _ _)

/-- The uniform dispersive constant for our fixed peak frequency profile. -/
def dispersionConst (n : ℕ) : ℝ := (π / P.rate) ^ ((n : ℝ) / 2)

theorem dispersionConst_pos (n : ℕ) : 0 < P.dispersionConst n :=
  Real.rpow_pos_of_pos (div_pos pi_pos P.rate_pos) _

/-- A pointwise majorant on the free Schrödinger orbit, valid in both
asymptotic time directions and uniform in the center. -/
theorem dispersion (hρ : 0 < ρ) (p : Space n) (t : ℝ) (ht : t ≠ 0) :
    ∀ᵐ x ∂volume, ‖(P.reference n).U t (packet hρ p) x‖ ≤
      P.dispersionConst n * |t| ^ (-((n : ℝ) / 2)) := by
  filter_upwards [P.packet_evolution hρ p t] with x hx
  rw [hx]
  refine (P.packetAmplitude_norm_le hρ t p x).trans ?_
  have hh := abs_pos.mpr ht
  have hl : π / ‖P.width ρ t‖ ≤ π / (P.rate * |t|) :=
    div_le_div_of_nonneg_left pi_pos.le (mul_pos P.rate_pos hh) (P.width_norm_le ρ t)
  refine (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ (n : ℝ) / 2)).trans_eq ?_
  rw [← div_div, Real.div_rpow (div_nonneg pi_pos.le P.rate_pos.le) hh.le,
    Real.rpow_neg hh.le, div_eq_mul_inv]
  rfl

end QM.WaveOperators.Particle
