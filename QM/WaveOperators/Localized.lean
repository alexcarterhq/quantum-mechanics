module

public import QM.WaveOperators.Velocity
public import QM.WaveOperators.Duhamel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Localized free propagation

The exact Fresnel factorization implies the free `L¹ → L∞` dispersive
bound on `L¹ ∩ L²`. Placing two bounded square-integrable multipliers
around the free propagator yields a bound in operator norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform InnerProductSpace

namespace QM.WaveOperators

namespace Particle

variable (P : Particle) {n : ℕ} {s : ℝ}

theorem prefactor_norm (hs : s ≠ 0) (n : ℕ) :
    ‖P.prefactor n s‖ = P.dispersionConst n * |s| ^ (-((n : ℝ) / 2)) := by
  have he := congrArg Real.sqrt (P.prefactor_norm_sq hs n)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (abs_nonneg _), show (n : ℝ) * (1 / 2) = n / 2 by ring] at he
  rw [he, flight, abs_inv, abs_mul, abs_of_pos P.velocityScale_pos,
    mul_inv, velocityScale, inv_div, Real.mul_rpow (div_nonneg pi_pos.le P.rate_pos.le)
      (inv_nonneg.mpr (abs_nonneg _)), Real.inv_rpow (abs_nonneg _),
    Real.rpow_neg (abs_nonneg _), dispersionConst]

/-- The sharp free dispersive bound, including negative physical time. -/
theorem dispersive (hs : s ≠ 0) (u : SpaceDHilbertSpace n)
    (hi : Integrable (u : Space n → ℂ)) :
    ∀ᵐ q ∂volume, ‖(P.reference n).U s u q‖ ≤
      P.dispersionConst n * |s| ^ (-((n : ℝ) / 2)) * ∫ y, ‖u y‖ := by
  let v := (chirp n).U (P.flight s) u
  have hv : (fun y => ‖v y‖) =ᵐ[volume] fun y => ‖u y‖ := by
    filter_upwards [chirp_ae (P.flight s) u] with y hy
    simp only [v, hy, norm_mul, chirpFactor_norm, one_mul]
  have hi' : Integrable (v : Space n → ℂ) :=
    hi.norm.mono' (Lp.aestronglyMeasurable v) hv.le
  have hF := forward_ae hi' v (EventuallyEq.refl _ _)
  filter_upwards [P.fresnel_ae hs u,
    (Measure.quasiMeasurePreserving_smul volume (P.flight_ne hs)).ae_eq_comp hF]
    with q hq hq'
  change fourierUnitary n v (P.flight s • q) = 𝓕 (v : Space n → ℂ) (P.flight s • q) at hq'
  rw [hq, norm_mul, norm_mul, chirpFactor_norm, one_mul, ← P.prefactor_norm hs]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change ‖fourierUnitary n v (P.flight s • q)‖ ≤ _
  rw [hq', ← integral_congr_ae hv]
  exact Real.norm_fourier_le_integral_norm _ _

end Particle

/-- A bounded real multiplier whose profile is also square-integrable. -/
structure Localizer where
  potential : Potential
  bound : ℝ
  nonneg : 0 ≤ bound
  bounded : ∀ᵐ q ∂volume, |potential.val q| ≤ bound

namespace Localizer

variable (L : Localizer)

theorem domain : L.potential.op.domain = ⊤ := by
  apply top_unique
  intro u _
  apply (mem_multiplier u).mpr
  refine (Lp.memLp u).of_le_mul (c := L.bound)
    ((L.potential.square.ofReal (K := ℂ)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [L.bounded] with q hq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

theorem action_linear_ae (u : SpaceDHilbertSpace 3) :
    L.potential.op.toLinearMap L.domain u =ᵐ[volume] fun q => (L.potential.val q : ℂ) * u q := by
  rw [LinearPMap.toLinearMap_apply_eq L.domain]
  exact multiplier_apply _

theorem action_linear_le (u : SpaceDHilbertSpace 3) :
    ‖L.potential.op.toLinearMap L.domain u‖ ≤ L.bound * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [L.action_linear_ae u, L.bounded] with q hq hb
  rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

def action : SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3 :=
  (L.potential.op.toLinearMap L.domain).mkContinuous L.bound L.action_linear_le

theorem action_ae (u : SpaceDHilbertSpace 3) :
    L.action u =ᵐ[volume] fun q => (L.potential.val q : ℂ) * u q := L.action_linear_ae u

theorem action_le (u : SpaceDHilbertSpace 3) : ‖L.action u‖ ≤ L.bound * ‖u‖ :=
  L.action_linear_le u

theorem action_le_of_bounded (u : SpaceDHilbertSpace 3) {C : ℝ}
    (hu : ∀ᵐ q ∂volume, ‖u q‖ ≤ C) : ‖L.action u‖ ≤ C * ‖L.potential.profile‖ :=
  L.potential.norm_le ⟨u, L.potential.mem_of_bounded hu⟩ hu

theorem action_integrable (u : SpaceDHilbertSpace 3) :
    Integrable (L.action u : Space 3 → ℂ) :=
  ((L.potential.square.ofReal (K := ℂ)).integrable_mul (Lp.memLp u)).congr (L.action_ae u).symm

theorem integral_action_le (u : SpaceDHilbertSpace 3) :
    (∫ q, ‖L.action u q‖) ≤ ‖L.potential.profile‖ * ‖u‖ := by
  let v := (Lp.memLp L.potential.profile).norm.toLp _
  let w := (Lp.memLp u).norm.toLp _
  have he : (∫ q, ‖L.action u q‖) = ⟪v, w⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [L.action_ae u, L.potential.profile_ae,
      (Lp.memLp L.potential.profile).norm.coeFn_toLp, (Lp.memLp u).norm.coeFn_toLp]
      with q h₁ h₂ h₃ h₄
    simp only [Real.inner_apply, v, w, h₁, h₃, h₄, h₂, norm_mul, mul_comm]
  have hn (x : SpaceDHilbertSpace 3) : ‖(Lp.memLp x).norm.toLp _‖ = ‖x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable x), Lp.norm_def]
  rw [he, ← hn L.potential.profile, ← hn u]
  exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) v w)

variable (P : Particle) (R : Localizer)

/-- The large-time coefficient for a pair of localizing multipliers. -/
def amplitude : ℝ := P.dispersionConst 3 * ‖L.potential.profile‖ * ‖R.potential.profile‖

theorem amplitude_nonneg : 0 ≤ L.amplitude P R :=
  mul_nonneg (mul_nonneg (P.dispersionConst_pos 3).le (norm_nonneg _)) (norm_nonneg _)

theorem localized_short (s : ℝ) (u : SpaceDHilbertSpace 3) :
    ‖L.action ((P.reference 3).U s (R.action u))‖ ≤ ‖u‖ * (L.bound * R.bound) := by
  refine (L.action_le _).trans ?_
  rw [Dynamics.norm]
  exact (mul_le_mul_of_nonneg_left (R.action_le u) L.nonneg).trans_eq (by ring)

theorem localized_long {s : ℝ} (hs : s ≠ 0) (u : SpaceDHilbertSpace 3) :
    ‖L.action ((P.reference 3).U s (R.action u))‖ ≤
      ‖u‖ * (L.amplitude P R * |s| ^ (-(3 / 2 : ℝ))) := by
  have hd := P.dispersive hs _ (R.action_integrable u)
  have hc := P.dispersionConst_pos 3
  refine (L.action_le_of_bounded _ hd).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R.integral_action_le u) (by positivity))
    (norm_nonneg _)).trans_eq ?_
  norm_num [amplitude]
  ring

open Gaussian

/-- Each free localized Gaussian orbit is time-integrable on either half-line. -/
theorem localized_packet (d : Direction) {ρ : ℝ} (hρ : 0 < ρ) (p : Space 3) :
    IntegrableOn (fun t => ‖L.action ((P.reference 3).U (d.time t) (packet hρ p))‖)
      (Set.Ioi 0) := by
  let g := fun t => ‖L.action ((P.reference 3).U (d.time t) (packet hρ p))‖
  have hg : Continuous g :=
    (L.action.continuous.comp
      (((P.reference 3).group.continuous (packet hρ p)).comp d.continuous)).norm
  have hi : IntegrableOn g (Set.Ioi 1) := by
    refine (P.majorant_integrable L.potential zero_lt_one).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hd := P.dispersion hρ p (d.time t) (d.time_ne ht₀)
    rw [d.abs_time, abs_of_pos ht₀] at hd
    rw [Real.norm_of_nonneg (show 0 ≤ g t from norm_nonneg _)]
    refine (L.action_le_of_bounded _ hd).trans_eq ?_
    norm_num [Particle.majorant]
    ring
  refine ((hg.integrableOn_Icc (a := 0) (b := 1)).union hi).mono_set ?_
  intro t ht
  exact (le_or_gt t 1).imp (fun h => ⟨le_of_lt ht, h⟩) (fun h => h)

end Localizer
end QM.WaveOperators
