module

public import QM.WaveOperators.EnergyLaw
public import QM.WaveOperators.Chirp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring

/-!
# Analyticity of Fourier transforms along radial lines

An exponential L¹ envelope for the amplitude and its first moment
gives a complex strip for the restriction of its Fourier transform
to each line. A nonzero value forces nonvanishing almost everywhere
on that line. No globally chosen analytic branch in frequency space
is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace FourierTransform

namespace QM.WaveOperators

variable {n : ℕ} {c : ℝ} {f : Space n → ℂ}

/-- Exponential decay in the integral sense needed for analytic Fourier rays. -/
structure ExponentialEnvelope (f : Space n → ℂ) (c : ℝ) : Prop where
  positive : 0 < c
  measurable : AEStronglyMeasurable f volume
  mass : Integrable (fun q => Real.exp (c * ‖q‖) * ‖f q‖)
  moment : Integrable (fun q => ‖q‖ * (Real.exp (c * ‖q‖) * ‖f q‖))

namespace ExponentialEnvelope

variable (h : ExponentialEnvelope f c) (p : Space n)

private def frequency (q : Space n) : ℝ := -2 * Real.pi * ⟪q, p⟫_ℝ

private def scale : ℝ := 2 * Real.pi * ‖p‖

private theorem frequency_bound (q : Space n) :
    |frequency p q| ≤ scale p * ‖q‖ := by
  rw [frequency, neg_mul, neg_mul, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm q p)
    (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by unfold scale; ring)

private def kernel (p : Space n) (z : ℂ) (q : Space n) :=
  Complex.exp (z * ((frequency p q : ℂ) * Complex.I))

private def strip (c : ℝ) (p : Space n) : Set ℂ :=
  {z | |z.im| * scale p < c}

private theorem strip_open : IsOpen (strip c p) :=
  isOpen_lt (by fun_prop) continuous_const

private theorem kernel_bound {z : ℂ} (hz : z ∈ strip c p) (q : Space n) :
    ‖kernel p z q‖ ≤ Real.exp (c * ‖q‖) := by
  rw [kernel, Complex.norm_exp, Real.exp_le_exp]
  have hr : (z * ((frequency p q : ℂ) * Complex.I)).re = -(z.im * frequency p q) := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hr]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (frequency_bound p q) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)

include h

theorem integrable : Integrable f := by
  refine h.mass.mono' h.measurable (Eventually.of_forall fun q => ?_)
  have he := Real.one_le_exp (mul_nonneg h.positive.le (norm_nonneg q))
  exact le_mul_of_one_le_left (norm_nonneg _) he

private theorem complex_differentiable :
    DifferentiableOn ℂ (fun z => ∫ q, kernel p z q * f q) (strip c p) := by
  let F := fun z q => kernel p z q * f q
  let G := fun z q => (kernel p z q * ((frequency p q : ℂ) * Complex.I)) * f q
  have hc (z : ℂ) : Continuous (kernel p z) := by unfold kernel frequency; fun_prop
  have hm (z : ℂ) : AEStronglyMeasurable (F z) volume :=
    (hc z).aestronglyMeasurable.mul h.measurable
  have hg (z : ℂ) : AEStronglyMeasurable (G z) volume := by
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) h.measurable
    unfold kernel frequency
    fun_prop
  intro z hz
  have hi : Integrable (F z) := by
    refine h.mass.mono' (hm z) (Eventually.of_forall fun q => ?_)
    rw [show F z q = kernel p z q * f q from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (kernel_bound p hz q) (norm_nonneg _)
  have hb : ∀ᵐ q ∂volume, ∀ w ∈ strip c p,
      ‖G w q‖ ≤ scale p * (‖q‖ * (Real.exp (c * ‖q‖) * ‖f q‖)) := by
    filter_upwards with q
    intro w hw
    unfold G
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_comm ‖kernel p w q‖, mul_assoc,
      ← mul_assoc (scale p)]
    exact mul_le_mul (frequency_bound p q)
      (mul_le_mul_of_nonneg_right (kernel_bound p hw q) (norm_nonneg _))
      (by positivity) (by unfold scale; positivity)
  have hd : ∀ᵐ q ∂volume, ∀ w ∈ strip c p, HasDerivAt (fun a => F a q) (G w q) w := by
    filter_upwards with q
    intro w _
    simpa only [one_mul, F, G, kernel, id_eq] using
      (((hasDerivAt_id w).mul_const ((frequency p q : ℂ) * Complex.I)).cexp.mul_const (f q))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ((strip_open p).mem_nhds hz) (Eventually.of_forall hm) hi (hg z) hb
      (h.moment.const_mul (scale p)) hd).2.differentiableAt.differentiableWithinAt

theorem analytic (p : Space n) : AnalyticOnNhd ℝ (fun r : ℝ => 𝓕 f (r • p)) univ := by
  let Φ := fun z => ∫ q, kernel p z q * f q
  have he : (fun r : ℝ => 𝓕 f (r • p)) = Φ ∘ Complex.ofRealCLM := by
    funext r
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with q
    change Complex.exp _ • f q = kernel p (r : ℂ) q * f q
    rw [smul_eq_mul, kernel, frequency, real_inner_smul_right]
    push_cast
    congr 2
    ring
  rw [he]
  intro r _
  have hm : (r : ℂ) ∈ strip c p := by
    change |(r : ℂ).im| * scale p < c
    simpa using h.positive
  have hΦ : AnalyticAt ℂ Φ (r : ℂ) :=
    (complex_differentiable h p).analyticAt ((strip_open p).mem_nhds hm)
  exact (hΦ.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt r)

theorem ae_nonzero (p : Space n) (hp : 𝓕 f p ≠ 0) :
    ∀ᵐ r : ℝ ∂volume, 𝓕 f (r • p) ≠ 0 := by
  have hdis := ((h.analytic p).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun hz => hp (by simpa using hz (mem_univ (1 : ℝ))))
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  exact ae_restrict_le_codiscreteWithin MeasurableSet.univ hdis

end ExponentialEnvelope
end QM.WaveOperators
