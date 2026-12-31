module

public import QM.WaveOperators.Fresnel
public import QM.WaveOperators.ShortRange
import Mathlib.Tactic.Ring

/-!
# Time of flight in scattering theory

At physical time `s` the apparatus reads `q/s`, with the sign of `s`.
For every free asymptote `x` its limiting law is the pushforward of the
Born measure of `𝓕 x` by `ξ ↦ (2πℏ/m) ξ`. The error bound holds uniformly
over measurable events. No regularity or boundedness of an event is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real Set
open scoped Topology

namespace QM.WaveOperators

variable {n : ℕ} {E : Set (Space n)}

theorem density_diff_le (hE : MeasurableSet E) (u v : SpaceDHilbertSpace n) :
    |(density u).real E - (density v).real E| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [← detector_weight hE, ← detector_weight hE, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul (add_le_add (detector_le hE _) (detector_le hE _)) ?_
    (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact detector_le _ _)

/-- The event registered by a detector for the apparent velocity. -/
def flightEvent (s : ℝ) (E : Set (Space n)) : Set (Space n) :=
  (fun q => s⁻¹ • q) ⁻¹' E

theorem measurable_flightEvent (s : ℝ) (hE : MeasurableSet E) :
    MeasurableSet (flightEvent s E) := hE.preimage (by fun_prop)

theorem Direction.time_ne (d : Direction) {t : ℝ} (ht : 0 < t) : d.time t ≠ 0 := by
  cases d
  · exact neg_ne_zero.mpr ht.ne'
  · exact ht.ne'

namespace Particle

variable (P : Particle) {s : ℝ}

/-- Cyclic frequency mapped to physical velocity. -/
def velocity (ξ : Space n) : Space n := P.velocityScale • ξ

theorem velocity_measurable (n : ℕ) : Measurable (P.velocity (n := n)) := by
  unfold velocity
  fun_prop

theorem velocity_eq (ξ : Space n) :
    P.velocity ξ = (2 * π * P.h.val / P.mass) • ξ := by
  rw [velocity, P.velocityScale_eq]

theorem velocity_flight (s : ℝ) (q : Space n) :
    P.velocity (P.flight s • q) = s⁻¹ • q := by
  rw [velocity, flight, smul_smul, mul_inv, mul_inv_cancel_left₀ P.velocityScale_pos.ne']

/-- The free velocity measure has total mass `‖x‖²`. -/
def velocityLaw (x : SpaceDHilbertSpace n) : Measure (Space n) :=
  (density (fourierUnitary n x)).map P.velocity

theorem velocityLaw_real (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    (P.velocityLaw x).real E = (density (fourierUnitary n x)).real (P.velocity ⁻¹' E) := by
  rw [Measure.real, velocityLaw, Measure.map_apply (P.velocity_measurable n) hE]
  rfl

theorem velocityLaw_mass (x : SpaceDHilbertSpace n) :
    (P.velocityLaw x).real univ = ‖x‖ ^ 2 := by
  rw [P.velocityLaw_real MeasurableSet.univ, preimage_univ, density_mass,
    LinearIsometryEquiv.norm_map]

theorem velocityLaw_probability {x : SpaceDHilbertSpace n} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (P.velocityLaw x) := by
  have : IsFiniteMeasure (P.velocityLaw x) := by unfold velocityLaw; infer_instance
  exact isProbabilityMeasure_iff_real.mpr (by rw [P.velocityLaw_mass, hx, one_pow])

theorem screen_detector (hs : s ≠ 0) (hE : MeasurableSet E) (u : SpaceDHilbertSpace n) :
    detector (measurable_flightEvent s hE) (P.screen n hs u) =
      P.screen n hs (detector (hE.preimage (P.velocity_measurable n)) u) := by
  apply Lp.ext
  let hD := hE.preimage (P.velocity_measurable n)
  filter_upwards [detector_ae (measurable_flightEvent s hE) (P.screen n hs u),
    P.screen_ae hs u, P.screen_ae hs (detector hD u),
    (Measure.quasiMeasurePreserving_smul volume (P.flight_ne hs)).ae_eq_comp
      (detector_ae hD u)] with q h₁ h₂ h₃ h₄
  change detector hD u (P.flight s • q) = (P.velocity ⁻¹' E).indicator u (P.flight s • q) at h₄
  have hi : P.flight s • q ∈ P.velocity ⁻¹' E ↔ q ∈ flightEvent s E := by
    rw [mem_preimage, P.velocity_flight]
    rfl
  rw [h₁, h₃, h₄]
  by_cases hq : q ∈ flightEvent s E
  · rw [indicator_of_mem hq, indicator_of_mem (hi.mpr hq), h₂]
  · rw [indicator_of_notMem hq, indicator_of_notMem (mt hi.mp hq), mul_zero, mul_zero]

theorem screen_weight (hs : s ≠ 0) (hE : MeasurableSet E) (v : SpaceDHilbertSpace n) :
    (density (P.screen n hs (fourierUnitary n v))).real (flightEvent s E) =
      (P.velocityLaw v).real E := by
  rw [← detector_weight (measurable_flightEvent s hE), P.screen_detector hs hE,
    P.screen_norm hs, detector_weight, P.velocityLaw_real hE]

/-- Exact finite-time readout. Only the initial quadratic phase separates
the observed position divided by signed time from the velocity law. -/
theorem free_flight_exact (hs : s ≠ 0) (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    (density ((P.reference n).U s x)).real (flightEvent s E) =
      (P.velocityLaw ((chirp n).U (P.flight s) x)).real E := by
  rw [P.fresnel hs, P.screen_weight hs hE]

theorem screen_distance (hs : s ≠ 0) (x : SpaceDHilbertSpace n) :
    ‖(P.reference n).U s x - P.screen n hs (fourierUnitary n x)‖ =
      ‖(chirp n).U (P.flight s) x - x‖ := by
  rw [P.fresnel hs, ← map_sub, P.screen_norm hs, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Statewise error estimate simultaneous for *all* velocity events. -/
theorem flight_error (hs : s ≠ 0) (hE : MeasurableSet E) (u x : SpaceDHilbertSpace n) :
    |(density u).real (flightEvent s E) - (P.velocityLaw x).real E| ≤
      (‖u‖ + ‖x‖) * (‖u - (P.reference n).U s x‖ + ‖(chirp n).U (P.flight s) x - x‖) := by
  rw [← P.screen_weight hs hE]
  refine (density_diff_le (measurable_flightEvent s hE) _ _).trans ?_
  rw [P.screen_norm hs, LinearIsometryEquiv.norm_map, ← P.screen_distance hs]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)

theorem flight_tendsto (d : Direction) :
    Tendsto (fun t => P.flight (d.time t)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.mul_const P.velocityScale⁻¹
  cases d
  · simpa [flight, Direction.time, mul_inv] using h.neg
  · simpa [flight, Direction.time, mul_inv] using h

theorem chirp_tendsto (d : Direction) (x : SpaceDHilbertSpace n) :
    Tendsto (fun t => (chirp n).U (P.flight (d.time t)) x) atTop (𝓝 x) := by
  simpa only [Dynamics.zero, Function.comp_def] using!
    ((chirp n).group.continuous x).continuousAt.tendsto.comp (P.flight_tendsto d)

/-- The velocity law of a free asymptote, uniformly over Borel events.
Only norm approximation to the reference trajectory is needed. -/
theorem flight_uniform (d : Direction) (x : SpaceDHilbertSpace n)
    {u : ℝ → SpaceDHilbertSpace n}
    (hu : Tendsto (fun t => ‖u t - (P.reference n).U (d.time t) x‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ E : Set (Space n), MeasurableSet E →
      |(density (u t)).real (flightEvent (d.time t) E) - (P.velocityLaw x).real E| < ε := by
  have hn : Tendsto (fun t => ‖u t‖) atTop (𝓝 ‖x‖) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun t => dist_nonneg) (fun t => ?_) hu
    rw [Real.dist_eq, ← (P.reference n).norm (d.time t) x]
    exact abs_norm_sub_norm_le _ _
  have hc : Tendsto (fun t => ‖(chirp n).U (P.flight (d.time t)) x - x‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (P.chirp_tendsto d x)
  have hb := (hn.add_const ‖x‖).mul (hu.add hc)
  rw [add_zero, mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with t ht ht₀
  intro E hE
  exact (P.flight_error (d.time_ne ht₀) hE (u t) x).trans_lt ht

theorem flight_limit (d : Direction) (x : SpaceDHilbertSpace n)
    {u : ℝ → SpaceDHilbertSpace n}
    (hu : Tendsto (fun t => ‖u t - (P.reference n).U (d.time t) x‖) atTop (𝓝 0))
    (hE : MeasurableSet E) :
    Tendsto (fun t => (density (u t)).real (flightEvent (d.time t) E)) atTop
      (𝓝 ((P.velocityLaw x).real E)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [P.flight_uniform d x hu hε] with t ht
  rw [Real.dist_eq]
  exact ht E hE

theorem free_flight (d : Direction) (x : SpaceDHilbertSpace n) (hE : MeasurableSet E) :
    Tendsto (fun t => (density ((P.reference n).U (d.time t) x)).real
      (flightEvent (d.time t) E)) atTop (𝓝 ((P.velocityLaw x).real E)) :=
  P.flight_limit d x (by simp) hE

variable (V : Potential) (d : Direction)

theorem wave_flight_uniform (x : SpaceDHilbertSpace 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ E : Set (Space 3), MeasurableSet E →
      |(density ((P.interacting V).U (d.time t) ((P.wave V d).W x))).real
        (flightEvent (d.time t) E) - (P.velocityLaw x).real E| < ε :=
  P.flight_uniform d x (P.wave_asymptotic V d x) hε

theorem wave_flight (x : SpaceDHilbertSpace 3) {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density ((P.interacting V).U (d.time t) ((P.wave V d).W x))).real
      (flightEvent (d.time t) E)) atTop (𝓝 ((P.velocityLaw x).real E)) :=
  P.flight_limit d x (P.wave_asymptotic V d x) hE

theorem flight_in_range {u : SpaceDHilbertSpace 3} (hu : u ∈ (P.wave V d).range)
    {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density ((P.interacting V).U (d.time t) u)).real
      (flightEvent (d.time t) E)) atTop (𝓝 ((P.velocityLaw ((P.wave V d).back u)).real E)) := by
  obtain ⟨x, rfl⟩ := ((P.wave V d).mem_range u).mp hu
  rw [WaveOperator.back_apply]
  exact P.wave_flight V d x hE

/-- For a normalized incoming state the outgoing velocity measure computed
with `S` is a probability measure precisely when an outgoing asymptote exists. -/
theorem S_probability_iff {x : SpaceDHilbertSpace 3} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (P.velocityLaw (P.S V x)) ↔
      (P.wave V .incoming).W x ∈ (P.wave V .outgoing).range := by
  have : IsFiniteMeasure (P.velocityLaw (P.S V x)) := by unfold velocityLaw; infer_instance
  rw [isProbabilityMeasure_iff_real, P.velocityLaw_mass, ← one_pow 2,
    sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    ← (P.wave V .outgoing).back_norm_eq_iff, LinearIsometry.norm_map, hx]
  rfl

/-- The prediction from the scattering operator holds for all Borel events
if and only if the incoming state lies in the outgoing range. The converse
already follows by measuring the total mass. -/
theorem S_flight_iff (x : SpaceDHilbertSpace 3) :
    (∀ E : Set (Space 3), MeasurableSet E →
      Tendsto (fun t => (density ((P.interacting V).U t ((P.wave V .incoming).W x))).real
        (flightEvent t E)) atTop (𝓝 ((P.velocityLaw (P.S V x)).real E))) ↔
    (P.wave V .incoming).W x ∈ (P.wave V .outgoing).range := by
  constructor
  · intro h
    have ht := h univ MeasurableSet.univ
    simp only [flightEvent, preimage_univ, density_mass, Dynamics.norm, LinearIsometry.norm_map,
      velocityLaw_mass] at ht
    have he : ‖P.S V x‖ ^ 2 = ‖x‖ ^ 2 := tendsto_nhds_unique ht tendsto_const_nhds
    rw [← (P.wave V .outgoing).back_norm_eq_iff, LinearIsometry.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  · intro h E hE
    have hu := (scattering_asymptote_iff (P.wave V .outgoing) (P.wave V .incoming) x).mpr h
    exact P.flight_limit .outgoing (P.S V x) hu hE

end Particle
end QM.WaveOperators
