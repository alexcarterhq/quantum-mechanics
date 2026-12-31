module

public import QM.WaveOperators.Velocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-time accuracy of the velocity measurement

For a unit Gaussian packet the free approximation error is bounded by a
constant times `1/|s|`. The interaction adds the previously established
Cook tail of order `1/√|s|`. Both estimates are uniform over detectors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform

namespace QM.WaveOperators

variable {n : ℕ}

theorem chirpFactor_error (a : ℝ) (q : Space n) :
    ‖chirpFactor a q - 1‖ ≤ π * |a| * ‖q‖ ^ 2 := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := π * a * ‖q‖ ^ 2)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos pi_pos,
    abs_of_nonneg (sq_nonneg ‖q‖)] at h
  refine le_of_eq_of_le ?_ h
  unfold chirpFactor
  push_cast
  congr 3
  ring

/-- A finite fourth spatial moment controls the phase error linearly. -/
theorem chirp_error (a : ℝ) (u : SpaceDHilbertSpace n)
    (v : SpaceDHilbertSpace n) (hv : ∀ᵐ q ∂volume, ‖q‖ ^ 2 * ‖u q‖ ≤ ‖v q‖) :
    ‖(chirp n).U a u - u‖ ≤ π * |a| * ‖v‖ := by
  have he : ‖(π * |a|) • v‖ = π * |a| * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← he]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub ((chirp n).U a u) u, chirp_ae a u, hv,
    Lp.coeFn_smul (π * |a|) v] with q h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, ← sub_one_mul, norm_mul, h₄, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ π * |a|)]
  refine (mul_le_mul_of_nonneg_right (chirpFactor_error a q) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

namespace Gaussian

private theorem packet_half_norm (p : Space n) :
    ∀ᵐ q ∂volume, ‖packet (half_pos pi_pos) p q‖ =
      (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-2 * π * ‖q - p‖ ^ 2) := by
  have h := inverse_ae (integrable_profile (half_pos pi_pos) p) (frequency (half_pos pi_pos) p)
    (frequency_ae (half_pos pi_pos) p)
  filter_upwards [h] with q hq
  rw [Real.fourierInv_eq_fourier_neg] at hq
  change packet (half_pos pi_pos) p q = 𝓕 (profile (π / 2) p) (-q) at hq
  rw [hq]
  unfold profile
  rw [fourier_gaussian_innerProductSpace' (show 0 < ((π / 2 : ℝ) : ℂ).re from half_pos pi_pos),
    neg_sub_neg, Space.finrank_eq_dim, norm_mul,
    show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg (half_pos pi_pos).le,
    show π / (π / 2) = 2 by field_simp, Complex.norm_exp,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  congr 2
  field_simp

private theorem moment_le (q p : Space n) :
    ‖q‖ ^ 2 * Real.exp (-2 * π * ‖q - p‖ ^ 2) ≤
      (2 * (π⁻¹ + ‖p‖ ^ 2)) * Real.exp (-π * ‖q - p‖ ^ 2) := by
  let r := ‖q - p‖ ^ 2
  have h₁ : ‖q‖ ^ 2 ≤ 2 * (r + ‖p‖ ^ 2) := by
    have h := norm_add_le (q - p) p
    rw [sub_add_cancel] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (by unfold r; nlinarith [sq_nonneg (‖q - p‖ - ‖p‖)])
  have h₂ : r ≤ π⁻¹ * Real.exp (π * r) := by
    rw [inv_mul_eq_div, le_div_iff₀ pi_pos]
    linarith [Real.add_one_le_exp (π * r)]
  have h₃ : ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 * Real.exp (π * r) :=
    le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (by unfold r; positivity))
  have h₄ : ‖q‖ ^ 2 ≤ 2 * (π⁻¹ + ‖p‖ ^ 2) * Real.exp (π * r) := by
    rw [mul_assoc, add_mul]
    exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by norm_num))
  refine (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  unfold r
  congr 2
  ring

theorem chirp_packet_error (a : ℝ) (p : Space n) :
    ‖(chirp n).U a (packet (half_pos pi_pos) p) - packet (half_pos pi_pos) p‖ ≤
      π * |a| * ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 * (π⁻¹ + ‖p‖ ^ 2))) := by
  let c := (2 : ℝ) ^ ((n : ℝ) / 2) * (2 * (π⁻¹ + ‖p‖ ^ 2))
  have hc : 0 ≤ c := by unfold c; positivity
  have hu : ‖packet pi_pos p‖ ≤ 1 := by
    have h₁ := packet_norm_sq pi_pos p
    have h₂ : π / (2 * π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [pi_pos])
    have h₃ := Real.rpow_le_one (by positivity) h₂ (by positivity : 0 ≤ (n : ℝ) / 2)
    nlinarith
  refine (chirp_error a _ (c • packet pi_pos p) ?_).trans ?_
  swap
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc hu) (by positivity)
  · filter_upwards [packet_half_norm p, packet_pi_ae p, Lp.coeFn_smul c (packet pi_pos p)]
      with q h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc, h₂, Complex.norm_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_left_comm]
    unfold c
    rw [mul_assoc ((2 : ℝ) ^ ((n : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_left (moment_le q p) (by positivity)

end Gaussian

open Gaussian

/-- A fully quantitative uniform error bound for a normalized incident or
outgoing Gaussian. The incident center `p` and detector `E` are arbitrary. -/
theorem Particle.packet_flight_error (P : Particle) (V : Potential) (d : Direction)
    (p : Space 3) {t : ℝ} (ht : 0 < t) {E : Set (Space 3)} (hE : MeasurableSet E) :
    let x := packet (half_pos pi_pos) p
    |(density ((P.interacting V).U (d.time t) ((P.wave V d).W x))).real
        (flightEvent (d.time t) E) - (P.velocityLaw x).real E| ≤
      2 * (2 * P.dispersionConst 3 * ‖V.profile‖ / P.h.val * t ^ (-(1 / 2 : ℝ)) +
        π * (P.velocityScale * t)⁻¹ * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (2 * (π⁻¹ + ‖p‖ ^ 2)))) := by
  intro x
  refine (P.flight_error (d.time_ne ht) hE _ x).trans ?_
  have hx : ‖x‖ = 1 := packet_unit p
  rw [Dynamics.norm, LinearIsometry.norm_map, hx, one_add_one_eq_two]
  refine mul_le_mul_of_nonneg_left (add_le_add (P.packet_asymptote_error V d _ p ht) ?_)
    (by norm_num)
  have hc := chirp_packet_error (P.flight (d.time t)) p
  rw [Particle.flight, abs_inv, abs_mul, abs_of_pos P.velocityScale_pos,
    Direction.abs_time, abs_of_pos ht, Nat.cast_ofNat] at hc
  exact hc

end QM.WaveOperators
