module

public import QM.WaveOperators.Born
public import QM.WaveOperators.SmallExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian probes of a finite ball

At every physical time the probability of being in the ball is strictly
greater for a packet centered there than for its translate by at least
two radii. The strict inequality persists after time integration.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Metric QuantumMechanics SpaceDHilbertSpace Real
open scoped InnerProductSpace ENNReal

namespace QM.WaveOperators

private theorem integral_strict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Set X} (hE : 0 < μ E) {f g : X → ℝ}
    (hf : IntegrableOn f E μ) (hg : IntegrableOn g E μ)
    (hlt : ∀ᵐ q ∂μ.restrict E, f q < g q) :
    (∫ q in E, f q ∂μ) < ∫ q in E, g q ∂μ := by
  have hn : 0 ≤ᵐ[μ.restrict E] (fun q => g q - f q) :=
    hlt.mono fun _ h => sub_nonneg.mpr h.le
  have hn' : NeBot (ae (μ.restrict E)) := ae_neBot.mpr fun he => by
    have h := Measure.restrict_apply_univ (μ := μ) E
    rw [he] at h
    exact hE.ne (by simpa using h)
  rw [← sub_pos, ← integral_sub hg hf]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp he.symm
  obtain ⟨q, hq, hq'⟩ := (hlt.and hz).exists
  exact (sub_pos.mpr hq).ne' hq'

namespace Particle

variable (P : Particle) {n : ℕ} {ρ r : ℝ}

private theorem packet_strict (hρ : 0 < ρ) (s : ℝ) {p y q : Space n}
    (hq : ‖q - p‖ < ‖q - y‖) :
    ‖P.packetAmplitude ρ s y q‖ < ‖P.packetAmplitude ρ s p q‖ := by
  have hw : P.width ρ s ≠ 0 := by
    intro h
    have hn := P.width_re ρ s
    rw [h, Complex.zero_re] at hn
    exact hρ.ne hn
  have hpow : ((π : ℂ) / P.width ρ s) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr pi_ne_zero) hw))
  simp only [packetAmplitude, norm_mul, Complex.norm_exp]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (norm_pos_iff.mpr hpow)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    zero_div, add_zero, width_re]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ hρ) (Complex.normSq_pos.mpr hw)
  exact mul_lt_mul_of_neg_left (pow_lt_pow_left₀ hq (norm_nonneg _) (by decide : 2 ≠ 0))
    (neg_neg_of_pos (sq_pos_of_pos pi_pos))

open Gaussian

/-- Exact comparison at each instant for any common frequency width. -/
theorem packet_ball_strict (hρ : 0 < ρ) (s : ℝ) {p y : Space 3} (hr : 0 < r)
    (hy : 2 * r ≤ dist y p) :
    (density ((P.reference 3).U s (packet hρ y))).real (ball p r) <
      (density ((P.reference 3).U s (packet hρ p))).real (ball p r) := by
  rw [density_real _ measurableSet_ball, density_real _ measurableSet_ball]
  refine integral_strict (measure_ball_pos volume p hr)
    (Lp.memLp _).norm.integrable_sq.integrableOn
    (Lp.memLp _).norm.integrable_sq.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (P.packet_evolution hρ p s), ae_restrict_of_ae (P.packet_evolution hρ y s)]
      with q hq hp' hy'
  have hnear : dist q p < r := mem_ball.mp hq
  have hfar : ‖q - p‖ < ‖q - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [dist_triangle y q p, dist_comm q y]
  rw [hp', hy']
  exact pow_lt_pow_left₀ (P.packet_strict hρ s hfar) (norm_nonneg _) (by decide)

end Particle

namespace Localizer

/-- A unit-height step on any measurable set of finite volume. -/
def region {E : Set (Space 3)} (hE : MeasurableSet E) (hf : volume E ≠ ∞) : Localizer :=
  ⟨Potential.step hE hf 1, 1, zero_le_one, by simpa using Potential.step_bound hE hf 1⟩

theorem region_action {E : Set (Space 3)} (hE : MeasurableSet E) (hf : volume E ≠ ∞) :
    (region hE hf).action = detector hE := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [(region hE hf).action_ae x, detector_ae hE x] with q h₁ h₂
  rw [h₁, h₂]
  by_cases hq : q ∈ E <;> simp [region, Potential.step, hq]

theorem region_couple {E : Set (Space 3)} (hE : MeasurableSet E) (hf : volume E ≠ ∞) (c : ℝ) :
    (region hE hf).couple c = Potential.step hE hf c := by
  have he : (fun q => c * (region hE hf).potential.val q) = (Potential.step hE hf c).val := by
    funext q
    by_cases hq : q ∈ E <;> simp [region, Potential.step, hq]
  have hinj : Function.Injective Potential.val := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    change v = w at h
    cases h
    rfl
  exact hinj he

variable (P : Particle) (d : Direction) {E : Set (Space 3)}
  (hE : MeasurableSet E) (hf : volume E ≠ ∞)

def occupation (E : Set (Space 3)) (x : SpaceDHilbertSpace 3) (t : ℝ) : ℝ :=
  (density ((P.reference 3).U (d.time t) x)).real E

theorem region_transition (x : SpaceDHilbertSpace 3) (t : ℝ) :
    (region hE hf).transition P d x x t = (occupation P d E x t : ℂ) := by
  rw [transition, contact, region_action, Projective.expectation (detector_projection hE),
    Projective.weight, detector_weight, occupation]

theorem occupation_integrable {x : SpaceDHilbertSpace 3} (hx : (region hE hf).Probe P x) :
    IntegrableOn (occupation P d E x) (Ioi 0) := by
  have hi := (region hE hf).transition_integrable P d x hx
  exact hi.re.congr (Eventually.of_forall fun t => by
    simp only [region_transition]
    rfl)

def dwell (E : Set (Space 3)) (x : SpaceDHilbertSpace 3) : ℝ :=
  ∫ t in Ioi (0 : ℝ), occupation P d E x t

/-- The diagonal coefficient is `−i/ℏ` times the entire unperturbed
dwell time in the region. -/
theorem firstBorn_region (x : SpaceDHilbertSpace 3) :
    (region hE hf).firstBorn P x x =
      (-Complex.I / (P.h.val : ℂ)) *
        ((dwell P .outgoing E x + dwell P .incoming E x : ℝ) : ℂ) := by
  rw [firstBorn_formula]
  simp only [region_transition, integral_complex_ofReal, Complex.ofReal_add, dwell]

open Gaussian

theorem dwell_ball_strict {ρ r : ℝ} (hρ : 0 < ρ) {p y : Space 3} (hr : 0 < r)
    (hy : 2 * r ≤ dist y p) :
    dwell P d (ball p r) (packet hρ y) < dwell P d (ball p r) (packet hρ p) := by
  let L := region (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
  have hi (z : Space 3) : IntegrableOn (occupation P d (ball p r) (packet hρ z)) (Ioi 0) :=
    occupation_integrable _ _ _ _ (L.packet_probe P hρ z)
  have hp : 0 < volume (Ioi (0 : ℝ)) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  exact integral_strict hp (hi y) (hi p) (Eventually.of_forall
    fun t => P.packet_ball_strict hρ (d.time t) hr hy)

/-- Two different diagonal matrix elements of the first Born term for a ball. -/
theorem firstBorn_ball_ne {ρ r : ℝ} (hρ : 0 < ρ) {p y : Space 3} (hr : 0 < r)
    (hy : 2 * r ≤ dist y p) :
    let L := region (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
    L.firstBorn P (packet hρ p) (packet hρ p) ≠ L.firstBorn P (packet hρ y) (packet hρ y) := by
  intro L he
  unfold L at he
  rw [firstBorn_region, firstBorn_region] at he
  have hn : -Complex.I / (P.h.val : ℂ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr P.h.2.ne')
  exact (add_lt_add (dwell_ball_strict P .outgoing hρ hr hy)
    (dwell_ball_strict P .incoming hρ hr hy)).ne'
    (Complex.ofReal_injective (mul_left_cancel₀ hn he))

end Localizer
end QM.WaveOperators
