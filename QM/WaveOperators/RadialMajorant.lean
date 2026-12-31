module

public import QM.WaveOperators.RadialGeometry
import Mathlib.Tactic.Ring

/-!
# An integrable majorant for the radial scattering integral

The constants are finite at each positive wave number. For `k=0`
they are independent of the frequency, so the free comparison can
be controlled in the full Hilbert norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics Constants Complex
open scoped Topology

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (d : Direction) (W : Band) (k : ℝ) (l : ℕ)
local notation "σ" => signum d

def chargeBound (ρ : ℝ) : ℝ := Real.exp (Real.pi * |charge A k ρ|)

theorem chargeBound_pos (ρ : ℝ) : 0 < chargeBound A k ρ := Real.exp_pos _

theorem index_bound {b : ℂ} (z : ℂ) (ρ : ℝ)
    (hr : b.re = (l : ℝ) + 1) (hi : |b.im| = |charge A k ρ|) :
    ‖z ^ (-(b+1))‖ ≤ chargeBound A k ρ / ‖z‖ ^ (l+2) := by
  refine (power_bound _ _).trans ?_
  rw [add_re,one_re,hr,add_im,one_im,add_zero,hi,
    show (l : ℝ) + 1 + 1 = ↑(l+2 : ℕ) by push_cast; ring,Real.rpow_natCast]
  exact le_rfl

theorem near_bound (ρ s : ℝ) :
    ‖pole 1 s ^ (-(nearIndex A d k l ρ+1))‖ ≤ chargeBound A k ρ / ‖pole 1 s‖ ^ (l+2) := by
  refine index_bound A k l _ ρ (nearIndex_re A d k l ρ) ?_
  simp [nearIndex,index,abs_mul,signum_abs]

theorem far_bound (ρ : ℝ) (z : ℂ) :
    ‖pole z (-(σ * ρ)) ^ (-(farIndex A d k l ρ+1))‖ ≤
      chargeBound A k ρ / ‖pole z (-(σ * ρ))‖ ^ (l+2) := by
  refine index_bound A k l _ ρ (farIndex_re A d k l ρ) ?_
  simp [farIndex,index,abs_mul,signum_abs]

def scaledBound (ρ : ℝ) : ℝ :=
  W.hi * numeratorBound A W k l * chargeBound A k ρ ^ 2 * geometricBound A W l

theorem scaledBound_nonneg (ρ : ℝ) : 0 ≤ scaledBound A W k l ρ :=
  mul_nonneg (mul_nonneg (mul_nonneg W.nonneg (numeratorBound_nonneg A W k l)) (sq_nonneg _))
    (geometricBound_pos A W l).le

theorem scaledBound_free (ρ : ℝ) :
    scaledBound A W 0 l ρ = scaledBound A W 0 l 1 := by
  simp [scaledBound,chargeBound,charge]

theorem scaled_bound {t ρ : ℝ} (ht : 1 ≤ t) (hρ : 0 < ρ) (s : ℝ) :
    ‖scaled A d W k l t ρ s‖ ≤
      scaledBound A W k l ρ / massFactor A ρ ^ (l+1) * (1+s^2)⁻¹ := by
  let p := point d t ρ s
  let z := exponent d t p
  let r := ‖pole z (-(σ * ρ))‖
  let u := ‖pole 1 s‖
  have hm := massFactor_pos A ρ
  by_cases hp : W.val p = 0
  · have hb := scaledBound_nonneg A W k l ρ
    simp only [scaled,show W.val (point d t ρ s) = 0 from hp,ofReal_zero,zero_mul,norm_zero]
    positivity
  have hr : 0 < r := norm_pos_iff.mpr (pole_ne
    (exponent_right d (zero_lt_one.trans_le ht) p) _)
  have hu : 0 < u := zero_lt_one.trans_le (pole_one_le _)
  have hg : massFactor A ρ ^ (l+1) * (1+s^2) ≤ geometricBound A W l * r^(l+2) * u^(l+2) :=
    geometric_estimate A d W l ht hρ hp
  have hn := numeratorBound_nonneg A W k l
  have hc := chargeBound_pos A k ρ
  have hw := W.nonneg
  have h₀ : ‖scaled A d W k l t ρ s‖ ≤
      W.hi * numeratorBound A W k l * (chargeBound A k ρ / r^(l+2)) *
        (chargeBound A k ρ / u^(l+2)) := by
    simp only [scaled,slow,norm_mul,oscillate_norm,mul_one]
    exact mul_le_mul (mul_le_mul
      (mul_le_mul (W.bound _) (numerator_bound A d W k l ht hp) (norm_nonneg _) hw)
      (far_bound A d k l ρ z) (norm_nonneg _) (mul_nonneg hw hn))
      (near_bound A d k l ρ s) (norm_nonneg _) (by positivity)
  refine h₀.trans ?_
  rw [← mul_div_assoc _ _ (r^(l+2)),div_mul_div_comm,← div_eq_mul_inv,div_div]
  unfold scaledBound
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hg' := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ W.hi * numeratorBound A W k l * chargeBound A k ρ ^ 2 by positivity)
  convert hg' using 1 <;> ring

def envelope (ρ s : ℝ) : ℝ :=
  scaledBound A W k l ρ / massFactor A ρ ^ (l+1) * (1+s^2)⁻¹

theorem envelope_integrable (ρ : ℝ) : Integrable (envelope A W k l ρ) :=
  integrable_inv_one_add_sq.const_mul _

theorem scaled_integrable {t ρ : ℝ} (ht : 1 ≤ t) (hρ : 0 < ρ) :
    Integrable (scaled A d W k l t ρ) :=
  (envelope_integrable A W k l ρ).mono' (scaled_measurable A d W k l t ρ).aestronglyMeasurable
    (Eventually.of_forall (scaled_bound A d W k l ht hρ))

def freeBound : ℝ := scaledBound A W 0 l 1 * ∫ s : ℝ, (1+s^2)⁻¹

theorem freeBound_nonneg : 0 ≤ freeBound A W l :=
  mul_nonneg (scaledBound_nonneg A W 0 l 1) (integral_nonneg fun _ => by positivity)

theorem integral_free_bound {t ρ : ℝ} (ht : 1 ≤ t) (hρ : 0 < ρ) :
    massFactor A ρ ^ (l+1) * ‖∫ s, scaled A d W 0 l t ρ s‖ ≤ freeBound A W l := by
  have hm := massFactor_pos A ρ
  have hb := norm_integral_le_of_norm_le (envelope_integrable A W 0 l ρ)
    (Eventually.of_forall (scaled_bound A d W 0 l ht hρ))
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hm.le _)).trans ?_
  unfold envelope freeBound
  rw [integral_const_mul,scaledBound_free A W l ρ,← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ hm.ne')]

end QM.WaveOperators.Dollard.Laplace
