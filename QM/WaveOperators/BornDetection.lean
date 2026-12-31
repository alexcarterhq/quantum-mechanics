module

public import QM.WaveOperators.BornProbability
public import QM.WaveOperators.AngularTransfer
import Mathlib.Tactic.Linarith

/-!
# Quadratic intensity in an initially empty detector

For a probe, the outgoing scattering law in absent velocity events has
leading term `c²` times the law of the first scattered vector. The limit
is uniform over these events. With a bounded integrable potential this
also predicts a position experiment, taking the large-time limit at
fixed coupling before the weak-coupling limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle)
variable {x : H} {c ε : ℝ} {E : Set (Space 3)}

theorem empty_velocity_eq (hx : L.Probe P x) (hc : c ≠ 0)
    (hE : MeasurableSet E) (hz : (P.velocityLaw x).real E = 0) :
    (P.velocityLaw (P.S (L.couple c) x)).real E / c ^ 2 =
      (P.velocityLaw (L.response P c x)).real E := by
  rw [← P.velocityProjection_weight hE, sq_eq_zero_iff, norm_eq_zero] at hz
  rw [← P.velocityProjection_weight hE, ← P.velocityProjection_weight hE, L.S_eq_add P hx,
    map_add, hz, zero_add, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_div_cancel_left₀ _ (pow_ne_zero _ hc)]

/-- Uniform in all initially empty velocity sets, including angular cuts. -/
theorem empty_velocity_uniform (hx : L.Probe P x) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ E : Set (Space 3), MeasurableSet E →
      (P.velocityLaw x).real E = 0 →
      |(P.velocityLaw (P.S (L.couple c) x)).real E / c ^ 2 -
        (P.velocityLaw (L.firstScattered P x)).real E| < ε := by
  have ht := L.response_limit P hx
  have he := (ht.norm.add_const ‖L.firstScattered P x‖).mul (ht.sub_const
    (L.firstScattered P x)).norm
  rw [sub_self, norm_zero, mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,
    (he.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)] with c hc h
  intro E hE hz
  rw [L.empty_velocity_eq P hx (show c ≠ 0 from hc) hE hz, P.velocityLaw_real hE,
    P.velocityLaw_real hE]
  refine lt_of_le_of_lt (density_diff_le (hE.preimage (P.velocity_measurable 3)) _ _) ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  exact h

/-- The predicted event weight to leading order. -/
theorem empty_velocity_limit (hx : L.Probe P x) (hE : MeasurableSet E)
    (hz : (P.velocityLaw x).real E = 0) :
    Tendsto (fun c : ℝ => (P.velocityLaw (P.S (L.couple c) x)).real E / c ^ 2)
      (𝓝[≠] 0) (𝓝 ((P.velocityLaw (L.firstScattered P x)).real E)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [L.empty_velocity_uniform P hx hε] with c hc
  rw [Real.dist_eq]
  exact hc E hE hz

theorem eventually_small (hV : Integrable L.potential.val) :
    ∀ᶠ c : ℝ in 𝓝 0, P.Small (L.couple c) := by
  have ht : Tendsto (fun c : ℝ => |c| * L.bornRatio P 1) (𝓝 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun c : ℝ => c) (𝓝 0) (𝓝 0) from tendsto_id).abs.mul_const
      (L.bornRatio P 1))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with c hc
  exact L.couple_small P hV zero_lt_one hc

/-- Uniform late-time position experiment. The time threshold may depend
on the coupling, but it is independent of the empty event. -/
theorem empty_flight_uniform (hV : Integrable L.potential.val) (hx : L.Probe P x) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ᶠ t : ℝ in atTop, ∀ E : Set (Space 3), MeasurableSet E →
      (P.velocityLaw x).real E = 0 →
      |(density ((P.interacting (L.couple c)).U t ((P.wave (L.couple c) .incoming).W x))).real
        (flightEvent t E) / c ^ 2 - (P.velocityLaw (L.firstScattered P x)).real E| < ε := by
  filter_upwards [self_mem_nhdsWithin,
    (L.eventually_small P hV).filter_mono nhdsWithin_le_nhds,
    L.empty_velocity_uniform P hx (half_pos hε)] with c hc hs he
  have hc₂ := sq_pos_of_ne_zero (show c ≠ 0 from hc)
  filter_upwards [P.small_S_flight_uniform _ hs x (mul_pos (half_pos hε) hc₂)] with t ht
  intro E hE hz
  refine lt_of_le_of_lt (abs_sub_le _ ((P.velocityLaw (P.S (L.couple c) x)).real E / c ^ 2)
    _) ?_
  have h₁ := (div_lt_iff₀ hc₂).mpr (ht E hE)
  rw [← sub_div, abs_div, abs_of_pos hc₂]
  exact (add_lt_add h₁ (he E hE hz)).trans_eq (add_halves ε)

/-- On a sector, the late detector is a fixed set in position space.
The initial absence hypothesis refers to the incoming velocity law. -/
theorem empty_sector_uniform (hV : Integrable L.potential.val) (hx : L.Probe P x) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ᶠ t : ℝ in atTop, ∀ (p : Space 3) (E : Set (Space 3)), IsSector p E →
      (P.velocityLaw x).real E = 0 →
      |(density ((P.interacting (L.couple c)).U t ((P.wave (L.couple c) .incoming).W x))).real E /
        c ^ 2 - (P.velocityLaw (L.firstScattered P x)).real E| < ε := by
  filter_upwards [L.empty_flight_uniform P hV hx hε] with c hc
  filter_upwards [hc, eventually_gt_atTop 0] with t ht ht₀
  intro p E hE hz
  simpa only [hE.flight_outgoing ht₀] using ht E hE.measurable hz

end QM.WaveOperators.Localizer
