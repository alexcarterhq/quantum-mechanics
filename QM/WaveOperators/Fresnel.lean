module

public import QM.WaveOperators.Chirp
public import QM.WaveOperators.Dispersion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact factorization of the free Schrödinger propagator

In cyclic frequencies the scale is `r = 2πℏs/m` at physical time `s`.
For nonzero `s` the free evolution factors as a quadratic phase, a signed
dilation, Plancherel, and a second quadratic phase. The scalar is a
ratio of two complex Gaussian integrals, keeping its branch explicit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform InnerProductSpace

namespace QM.WaveOperators

variable {n : ℕ}

namespace Gaussian

/-- A translated, phase-modulated Gaussian in position space. -/
def modified (a : ℝ) (p q : Space n) : ℂ :=
  chirpFactor a q * Complex.exp (-(π : ℂ) * (‖q - p‖ : ℂ) ^ 2)

theorem modified_integrable (a : ℝ) (p : Space n) : Integrable (modified a p) := by
  have hc : Continuous (modified a p) := by unfold modified chirpFactor; fun_prop
  refine ((integrable_profile pi_pos (0 : Space n)).comp_sub_right p).mono
    hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun q => by
    simp [modified, chirpFactor_norm, profile]

theorem packet_pi_ae (p : Space n) :
    packet pi_pos p =ᵐ[volume] fun q => Complex.exp (-(π : ℂ) * (‖q - p‖ : ℂ) ^ 2) := by
  have h := inverse_ae (integrable_profile pi_pos p) (frequency pi_pos p) (frequency_ae pi_pos p)
  refine h.trans (Eventually.of_forall fun q => ?_)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [Real.fourierInv_eq_fourier_neg]
  unfold profile
  rw [fourier_gaussian_innerProductSpace' (show 0 < (π : ℂ).re from pi_pos), neg_sub_neg,
    div_self hπ, Complex.one_cpow, one_mul]
  congr 1
  field_simp

theorem fourier_modified_ae (a : ℝ) (p : Space n) :
    fourierUnitary n ((chirp n).U a (packet pi_pos p)) =ᵐ[volume] 𝓕 (modified a p) := by
  apply forward_ae (modified_integrable a p)
  filter_upwards [chirp_ae a (packet pi_pos p), packet_pi_ae p] with q h₁ h₂
  rw [h₁, h₂]
  rfl

def beta (a : ℝ) : ℂ := (π : ℂ) - (π : ℂ) * Complex.I * (a : ℂ)

theorem beta_pos (a : ℝ) : 0 < (beta a).re := by simp [beta, pi_pos]

theorem beta_ne (a : ℝ) : beta a ≠ 0 := by
  intro h
  have hp := beta_pos a
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

private theorem complete_square (a : ℝ) (p q y : Space n) :
    chirpFactor a q * (Complex.exp (((-2 * π * ⟪p + y, a • q⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      modified a p (p + y)) =
    chirpFactor a (p - q) * Complex.exp (-beta a * (‖y‖ : ℂ) ^ 2 +
      2 * (π : ℂ) * Complex.I * (a : ℂ) * (⟪p - q, y⟫_ℝ : ℂ)) := by
  simp only [modified, chirpFactor, beta, smul_eq_mul, ← Complex.exp_add, add_sub_cancel_left]
  congr 1
  rw [← Complex.ofReal_pow ‖p + y‖, ← Complex.ofReal_pow ‖p - q‖,
    norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_add_left,
    inner_sub_left, real_inner_comm y q]
  push_cast
  ring

theorem fourier_modified (a : ℝ) (p q : Space n) :
    chirpFactor a q * 𝓕 (modified a p) (a • q) =
      ((π : ℂ) / beta a) ^ ((n : ℂ) / 2) *
        Complex.exp (((π : ℂ) * Complex.I * (a : ℂ) +
          (2 * (π : ℂ) * Complex.I * (a : ℂ)) ^ 2 / (4 * beta a)) *
          (‖q - p‖ : ℂ) ^ 2) := by
  rw [Real.fourier_eq', ← integral_add_left_eq_self _ p, ← integral_const_mul]
  simp_rw [complete_square]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (beta_pos a),
    Space.finrank_eq_dim, mul_left_comm, chirpFactor, ← Complex.exp_add, norm_sub_rev p q]
  congr 2
  ring

end Gaussian

namespace Particle

open Gaussian

variable (P : Particle)

/-- Physical velocity per unit of cyclic frequency. -/
def velocityScale : ℝ := P.rate / π

theorem velocityScale_pos : 0 < P.velocityScale := div_pos P.rate_pos pi_pos

theorem velocityScale_eq : P.velocityScale = 2 * π * P.h.val / P.mass := by
  have hh := P.h.2
  have hm := P.mass_pos
  unfold velocityScale rate scale
  field_simp

/-- Inverse signed scale at physical time `s`. -/
def flight (s : ℝ) : ℝ := (P.velocityScale * s)⁻¹

variable {s : ℝ}

theorem flight_ne (hs : s ≠ 0) : P.flight s ≠ 0 :=
  inv_ne_zero (mul_ne_zero P.velocityScale_pos.ne' hs)

theorem flight_scale (hs : s ≠ 0) : P.rate * s * P.flight s = π := by
  have hr := P.rate_pos
  unfold flight velocityScale
  field_simp

private theorem width_ne (s : ℝ) : P.width π s ≠ 0 := by
  intro h
  have hw := P.width_re π s
  rw [h, Complex.zero_re] at hw
  exact pi_ne_zero hw.symm

private theorem beta_width (hs : s ≠ 0) :
    beta (P.flight s) = -Complex.I * (P.flight s : ℂ) * P.width π s := by
  have hh := congrArg Complex.ofReal (P.flight_scale hs)
  rw [Complex.ofReal_mul] at hh
  unfold beta width
  calc
    _ = -((P.rate * s : ℝ) : ℂ) * (P.flight s : ℂ) * Complex.I ^ 2 -
        (π : ℂ) * Complex.I * (P.flight s : ℂ) := by
      rw [neg_mul, hh, Complex.I_sq]
      ring
    _ = _ := by ring

private theorem coefficient (hs : s ≠ 0) :
    (π : ℂ) * Complex.I * (P.flight s : ℂ) +
      (2 * (π : ℂ) * Complex.I * (P.flight s : ℂ)) ^ 2 / (4 * beta (P.flight s)) =
      -(π : ℂ) ^ 2 / P.width π s := by
  apply mul_right_cancel₀ (beta_ne (P.flight s))
  calc
    _ = (π : ℂ) ^ 2 * Complex.I * (P.flight s : ℂ) := by
      have hb := beta_ne (P.flight s)
      field_simp
      unfold beta
      ring
    _ = _ := by
      rw [P.beta_width hs]
      have hw := P.width_ne s
      field_simp

/-- Exact prefactor as a ratio of Gaussian normalizations. Both
complex powers are principal powers of numbers in the right half-plane. -/
def prefactor (n : ℕ) (s : ℝ) : ℂ :=
  ((π : ℂ) / P.width π s) ^ ((n : ℂ) / 2) /
    ((π : ℂ) / beta (P.flight s)) ^ ((n : ℂ) / 2)

theorem packet_fresnel (hs : s ≠ 0) (p q : Space n) :
    P.packetAmplitude π s p q =
      P.prefactor n s * (chirpFactor (P.flight s) q *
        𝓕 (modified (P.flight s) p) (P.flight s • q)) := by
  have hb : ((π : ℂ) / beta (P.flight s)) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl
      (div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) (beta_ne _)))
  rw [fourier_modified, P.coefficient hs, prefactor, ← mul_assoc, div_mul_cancel₀ _ hb,
    packetAmplitude, div_mul_eq_mul_div]

/-- The final dilation and phase, acting on the transformed state. -/
def screen (n : ℕ) (hs : s ≠ 0) : SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  P.prefactor n s • ((chirp n).U (P.flight s)).comp (pull (P.flight_ne hs))

theorem screen_ae (hs : s ≠ 0) (u : SpaceDHilbertSpace n) :
    P.screen n hs u =ᵐ[volume] fun q => P.prefactor n s *
      (chirpFactor (P.flight s) q * u (P.flight s • q)) := by
  filter_upwards [Lp.coeFn_smul (P.prefactor n s)
      ((chirp n).U (P.flight s) (pull (P.flight_ne hs) u)),
    chirp_ae (P.flight s) (pull (P.flight_ne hs) u), pull_ae (P.flight_ne hs) u]
      with q h₁ h₂ h₃
  exact h₁.trans (by rw [Pi.smul_apply, h₂, h₃, smul_eq_mul])

private theorem fresnel_map (hs : s ≠ 0) (n : ℕ) :
    (P.reference n).U s = (P.screen n hs).comp
      ((fourierUnitary n).toLinearIsometry.toContinuousLinearMap.comp
        ((chirp n).U (P.flight s))) := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (packet_span pi_pos n)) ?_
  rintro _ ⟨p, rfl⟩
  let v := fourierUnitary n ((chirp n).U (P.flight s) (packet pi_pos p))
  change (P.reference n).U s (packet pi_pos p) = P.screen n hs v
  apply Lp.ext
  filter_upwards [P.packet_evolution pi_pos p s, P.screen_ae hs v,
    (Measure.quasiMeasurePreserving_smul volume (P.flight_ne hs)).ae_eq_comp
      (fourier_modified_ae (P.flight s) p)] with q h₁ h₂ h₃
  change v (P.flight s • q) = _ at h₃
  rw [h₁, h₂, h₃]
  exact P.packet_fresnel hs p q

/-- Free Schrödinger evolution in the exact Fresnel form, as an equality
of Hilbert-space vectors. This holds for all initial data in `L²`. -/
theorem fresnel (hs : s ≠ 0) (u : SpaceDHilbertSpace n) :
    (P.reference n).U s u =
      P.screen n hs (fourierUnitary n ((chirp n).U (P.flight s) u)) :=
  DFunLike.congr_fun (P.fresnel_map hs n) u

theorem fresnel_ae (hs : s ≠ 0) (u : SpaceDHilbertSpace n) :
    (P.reference n).U s u =ᵐ[volume] fun q => P.prefactor n s *
      (chirpFactor (P.flight s) q *
        fourierUnitary n ((chirp n).U (P.flight s) u) (P.flight s • q)) := by
  rw [P.fresnel hs]
  exact P.screen_ae hs _

theorem screen_norm (hs : s ≠ 0) (u : SpaceDHilbertSpace n) :
    ‖P.screen n hs u‖ = ‖u‖ := by
  have he := P.fresnel hs ((chirp n).U (-P.flight s) ((fourierUnitary n).symm u))
  rw [Dynamics.cancel', LinearIsometryEquiv.apply_symm_apply] at he
  rw [← he, Dynamics.norm, Dynamics.norm, LinearIsometryEquiv.norm_map]

theorem prefactor_norm_sq (hs : s ≠ 0) (n : ℕ) :
    ‖P.prefactor n s‖ ^ 2 = |P.flight s| ^ n := by
  let u := packet (half_pos pi_pos) (0 : Space n)
  have hu : ‖u‖ = 1 := packet_unit _
  have hp := congrArg (fun y : ℝ => y ^ 2) (P.screen_norm hs u)
  change ‖P.prefactor n s • (chirp n).U (P.flight s) (pull (P.flight_ne hs) u)‖ ^ 2 =
    ‖u‖ ^ 2 at hp
  rw [norm_smul, mul_pow, Dynamics.norm, pull_norm_sq, hu, one_pow, mul_one,
    abs_inv, abs_pow, ← div_eq_mul_inv] at hp
  exact (div_eq_one_iff_eq (pow_ne_zero n (abs_ne_zero.mpr (P.flight_ne hs)))).mp hp

end Particle
end QM.WaveOperators
