module

public import QM.WaveOperators.Free
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A total family of Gaussian packets

Modulating one nonvanishing Gaussian in frequency space gives all
spatial translates of the same packet. They form a total family by
injectivity of the inverse Plancherel transform. Each lies in the
kinetic domain. The width parameter may be chosen arbitrarily.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform InnerProductSpace

namespace QM.WaveOperators.Gaussian

variable {n : ℕ} {ρ : ℝ}

/-- Frequency amplitude, with spatial center `p` and Gaussian parameter `ρ`. -/
def profile (ρ : ℝ) (p ξ : Space n) : ℂ :=
  Complex.exp (-(ρ : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
    2 * (π : ℂ) * Complex.I * (⟪-p, ξ⟫_ℝ : ℂ))

theorem profile_ne_zero (ρ : ℝ) (p ξ : Space n) : profile ρ p ξ ≠ 0 :=
  Complex.exp_ne_zero _

theorem norm_profile (ρ : ℝ) (p ξ : Space n) :
    ‖profile ρ p ξ‖ = Real.exp (-ρ * ‖ξ‖ ^ 2) := by
  rw [profile, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, sq]

theorem profile_shift (ρ : ℝ) (p ξ : Space n) :
    profile ρ p ξ = Complex.exp (((-2 * π * ⟪ξ, p⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      profile ρ 0 ξ := by
  simp only [profile, neg_zero, inner_zero_left, Complex.ofReal_zero, mul_zero,
    add_zero, ← Complex.exp_add, inner_neg_left, real_inner_comm p]
  congr 1
  push_cast
  ring

variable (hρ : 0 < ρ)

include hρ in
theorem norm_profile_le (p ξ : Space n) : ‖profile ρ p ξ‖ ≤ 1 := by
  rw [norm_profile, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (sq_nonneg _)

include hρ in
theorem integrable_profile (p : Space n) : Integrable (profile ρ p) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (ρ : ℂ).re from hρ) (2 * π * Complex.I) (-p)

include hρ in
theorem mem_profile (p : Space n) : MemLp (profile ρ p) 2 volume := by
  have hi := integrable_profile hρ p
  refine (memLp_two_iff_integrable_sq_norm hi.1).mpr
    (hi.norm.mono' (hi.1.norm.pow 2) ?_)
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_profile_le hρ p ξ)

/-- Frequency state and its inverse unitary image in position space. -/
def frequency (p : Space n) : SpaceDHilbertSpace n := (mem_profile hρ p).toLp _

theorem frequency_ae (p : Space n) : frequency hρ p =ᵐ[volume] profile ρ p :=
  (mem_profile hρ p).coeFn_toLp

def packet (p : Space n) : SpaceDHilbertSpace n := (fourierUnitary n).symm (frequency hρ p)

theorem packet_frequency (p : Space n) : fourierUnitary n (packet hρ p) = frequency hρ p :=
  (fourierUnitary n).apply_symm_apply _

theorem packet_norm_sq (p : Space n) :
    ‖packet hρ p‖ ^ 2 = (π / (2 * ρ)) ^ ((n : ℝ) / 2) := by
  rw [packet, LinearIsometryEquiv.norm_map, Coulomb.l2_norm]
  have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space n)
    (b := 2 * ρ) (by positivity)
  rw [Space.finrank_eq_dim] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [frequency_ae hρ p] with ξ hx
  rw [hx, norm_profile, sq, ← Real.exp_add]
  congr 1
  ring

/-- This particular width gives normalized test states without any
additional scalar factor. -/
theorem packet_unit (p : Space n) : ‖packet (half_pos pi_pos) p‖ = 1 := by
  have he := packet_norm_sq (half_pos pi_pos) p
  rw [mul_div_cancel₀ _ two_ne_zero, div_self pi_ne_zero, Real.one_rpow] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [he, one_pow])

private theorem weighted_exp_bound (r : ℝ) (hρ : 0 < ρ) :
    r * Real.exp (-ρ * r) ≤ (2 / ρ) * Real.exp (-(ρ / 2) * r) := by
  have h₁ : r ≤ (2 / ρ) * Real.exp (ρ / 2 * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith [Real.add_one_le_exp (ρ / 2 * r)]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem packet_mem_free (P : Particle) (p : Space n) : packet hρ p ∈ (P.free n).domain := by
  rw [P.mem_free, packet_frequency]
  have hm : MemLp (fun ξ => (P.energy ξ : ℂ) * profile ρ p ξ) 2 volume := by
    refine (mem_profile (half_pos hρ) p).of_le_mul (c := P.scale * (2 / ρ))
      ((Complex.continuous_ofReal.comp
        (P.energy_continuous n)).aestronglyMeasurable.mul (mem_profile hρ p).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.energy_nonneg ξ),
      norm_profile, norm_profile, Particle.energy, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_exp_bound _ hρ) P.scale_pos.le
  refine hm.ae_eq ?_
  filter_upwards [frequency_ae hρ p] with ξ hξ
  rw [hξ]

/-- Translates of a single Gaussian have dense complex linear span. -/
theorem packet_span (n : ℕ) :
    (Submodule.span ℂ (Set.range (packet (n := n) hρ))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  let v := fourierUnitary n u
  let g := frequency hρ (0 : Space n)
  have ho (p : Space n) : ⟪v, frequency hρ p⟫_ℂ = 0 := by
    rw [← packet_frequency, show v = fourierUnitary n u from rfl,
      LinearIsometryEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span (Set.mem_range_self p))
  let f := fun ξ => ⟪v ξ, g ξ⟫_ℂ
  have hi : Integrable f := L2.integrable_inner (𝕜 := ℂ) v g
  have h₂ : MemLp f 2 volume := by
    refine (Lp.memLp v).of_le_mul (c := 1) hi.aestronglyMeasurable ?_
    filter_upwards [frequency_ae hρ (0 : Space n)] with ξ hξ
    refine (norm_inner_le_norm (𝕜 := ℂ) (v ξ) (g ξ)).trans ?_
    rw [show g ξ = profile ρ 0 ξ from hξ, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_profile_le hρ _ _)
  have hz : 𝓕⁻ f = 0 := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq', Pi.zero_apply, ← ho (-x), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [frequency_ae hρ (-x), frequency_ae hρ (0 : Space n)] with ξ hx h₀
    rw [hx, profile_shift, ← show g ξ = profile ρ 0 ξ from h₀, ← smul_eq_mul (Complex.exp _),
      inner_smul_right, smul_eq_mul]
  have he := inverse_ae hi (h₂.toLp f) h₂.coeFn_toLp
  rw [hz] at he
  have hv : h₂.toLp f = 0 := (fourierUnitary n).symm.injective
    ((Lp.eq_zero_iff_ae_eq_zero.mpr he).trans (map_zero _).symm)
  have hf : f =ᵐ[volume] 0 := h₂.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv)
  apply (fourierUnitary n).injective
  rw [map_zero, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hf, frequency_ae hρ (0 : Space n)] with ξ hξ h₀
  change ⟪v ξ, g ξ⟫_ℂ = 0 at hξ
  rw [RCLike.inner_apply, show g ξ = profile ρ 0 ξ from h₀, mul_eq_zero] at hξ
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (hξ.resolve_left (profile_ne_zero _ _ _))

end QM.WaveOperators.Gaussian
