module

public import QM.Wave.Fourier
public import QM.Wave.Plancherel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Position-space shape of the finite-band packet

An amplitude constant on the frequency interval [0,K] gives a modulated
sinc in position space. The phase factor is essential because the interval
is centered at K/2. The density is K sinc²(π K x), including at x=0.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped FourierTransform

namespace QM.Wave

theorem band_integrable (K : ℝ) : Integrable (band K) := by
  rw [band, integrable_indicator_iff measurableSet_Icc]
  exact continuous_const.integrableOn_Icc

private theorem centered_exponential (a K : ℝ) :
    (∫ k in -(K/2)..K/2, Complex.exp (↑(a * k) * Complex.I)) =
      (K : ℂ) * Real.sinc (a * (K / 2)) := by
  by_cases ha : a = 0
  · simp [ha, Complex.real_smul]
  have he := intervalIntegral.integral_comp_mul_left
    (a := -(K / 2)) (b := K / 2) (fun t => Complex.exp (↑t * Complex.I)) ha
  rw [he, mul_neg, integral_exp_mul_I_eq_sinc, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have ha' := Complex.ofReal_ne_zero.mpr ha
  field_simp

private theorem band_exponential (a K : ℝ) :
    (∫ k in (0 : ℝ)..K, Complex.exp (↑(a * k) * Complex.I)) =
      (K : ℂ) * Real.sinc (a * (K / 2)) * Complex.exp (↑(a * (K / 2)) * Complex.I) := by
  have hs := intervalIntegral.integral_comp_add_right (a := -(K / 2)) (b := K / 2)
    (fun k => Complex.exp (↑(a * k) * Complex.I)) (K / 2)
  rw [neg_add_cancel, add_halves] at hs
  rw [← hs]
  simp_rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [intervalIntegral.integral_mul_const, centered_exponential]

/-- An everywhere defined, continuous position representative. -/
def sincPacket (K x : ℝ) : ℂ :=
  (Real.sqrt K : ℂ) * Real.sinc (Real.pi * K * x) *
    Complex.exp (↑(Real.pi * K * x) * Complex.I)

theorem sincPacket_continuous (K : ℝ) : Continuous (sincPacket K) := by
  unfold sincPacket
  fun_prop

@[simp] theorem sincPacket_zero (K : ℝ) : sincPacket K 0 = Real.sqrt K := by
  simp [sincPacket]

/-- Explicit evaluation of the inverse Fourier integral of the flat band. -/
theorem fourierInv_band {K : ℝ} (hK : 0 < K) (x : ℝ) :
    𝓕⁻ (band K) x = sincPacket K x := by
  rw [Real.fourierInv_eq']
  let a := 2 * Real.pi * x
  have hi : (fun k : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ k x) * Complex.I) • band K k) =
      (Icc 0 K).indicator (fun k => Complex.exp (↑(a * k) * Complex.I) *
        (Real.sqrt K : ℂ)⁻¹) := by
    funext k
    by_cases hk : k ∈ Icc 0 K
    · simp only [band, indicator_of_mem hk, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, a, mul_assoc]
    · simp [band, hk]
  rw [hi, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hK.le, intervalIntegral.integral_mul_const,
    band_exponential, show a * (K / 2) = Real.pi * K * x by dsimp [a]; ring]
  have hs : (Real.sqrt K : ℂ) ^ 2 = K := by exact_mod_cast Real.sq_sqrt hK.le
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hK).ne'
  rw [sincPacket, ← hs]
  field_simp

/-- The physical L² vector has the sinc representative almost everywhere. -/
theorem packet_ae {K : ℝ} (hK : 0 < K) : ⇑(packet K) =ᵐ[volume] sincPacket K :=
  (fourierInv_integral_ae (band_integrable K) (band_memLp K)).trans
    (Filter.Eventually.of_forall (fourierInv_band hK))

theorem sincPacket_density {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ‖sincPacket K x‖ ^ 2 = K * Real.sinc (Real.pi * K * x) ^ 2 := by
  rw [sincPacket, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    sq_abs, sq_abs, Real.sq_sqrt hK.le]

/-- Exact position probability at preparation time for every Borel detector. -/
theorem packet_position {K : ℝ} (hK : 0 < K) {s : Set ℝ} (hs : MeasurableSet s) :
    (born (packet K)).real s = ∫ x in s, K * Real.sinc (Real.pi * K * x) ^ 2 := by
  rw [born_real (Lp.memLp _) hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (packet_ae hK)] with x hx
  rw [hx, sincPacket_density hK]

theorem sincPacket_normalized {K : ℝ} (hK : 0 < K) :
    (∫ x : ℝ, K * Real.sinc (Real.pi * K * x) ^ 2) = 1 := by
  rw [← setIntegral_univ, ← packet_position hK MeasurableSet.univ, born_mass,
    norm_packet hK, one_pow]

/-! ## Second moments and sharp edges -/

/-- A measurable real multiplier is square integrable in the Born law
exactly when multiplying the amplitude gives another L² function. -/
theorem born_second_moment_iff (ψ : Hilbert) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂born ψ) ≠ ⊤ ↔
      MemLp (fun x => (g x : ℂ) * ψ x) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => (g x : ℂ) * ψ x) volume :=
    (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)
  rw [born, lintegral_withDensity_eq_lintegral_mul₀
    ((Lp.aestronglyMeasurable ψ).norm.aemeasurable.pow_const 2).ennreal_ofReal
    (hg.pow_const 2).ennreal_ofReal.aemeasurable, memLp_two_iff_integrable_sq_norm hm,
    ← lintegral_ofReal_ne_top_iff_integrable (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

private theorem sine_sq_not_integrable {K : ℝ} (hK : 0 < K) :
    ¬ Integrable (fun x : ℝ => Real.sin (Real.pi * K * x) ^ 2) := by
  intro h
  let f := fun x : ℝ => Real.sin (Real.pi * K * x) ^ 2
  have hπ := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ x, f x) * (2 * K))
  have hle : (∫ x in (0 : ℝ)..(n : ℝ) / K, f x) ≤ ∫ x, f x := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_le_integral h (Eventually.of_forall fun x => sq_nonneg _)
  have hval : (∫ x in (0 : ℝ)..(n : ℝ) / K, f x) = (n : ℝ) / (2 * K) := by
    unfold f
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2)
        (mul_pos hπ hK).ne', mul_zero,
      show Real.pi * K * ((n : ℝ) / K) = n * Real.pi by field_simp,
      integral_sin_sq, Real.sin_nat_mul_pi, Real.sin_zero, smul_eq_mul]
    field_simp
    ring
  rw [hval] at hle
  exact hn.not_ge ((div_le_iff₀ (mul_pos zero_lt_two hK)).mp hle)

/-- The sharp frequency cutoffs give a non-square-integrable position-weighted
wavefunction, despite the finite norm of the original state. -/
theorem packet_position_not_memLp {K : ℝ} (hK : 0 < K) :
    ¬ MemLp (fun x : ℝ => (x : ℂ) * packet K x) 2 volume := by
  intro hm
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  apply sine_sq_not_integrable hK
  refine (hi.const_mul (Real.pi ^ 2 * K)).congr ?_
  filter_upwards [packet_ae hK] with x hx
  rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sincPacket_density hK]
  have hs (r : ℝ) : r * Real.sinc r = Real.sin r := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [Real.sinc_of_ne_zero hr, mul_div_cancel₀ _ hr]
  rw [← hs (Real.pi * K * x)]
  ring

/-- The position law at preparation has infinite second moment. -/
theorem packet_position_second_moment {K : ℝ} (hK : 0 < K) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂born (packet K)) = ⊤ := by
  by_contra h
  exact packet_position_not_memLp hK ((born_second_moment_iff (packet K) measurable_id).mp h)

end QM.Wave
