module

public import QM.WaveOperators.DollardAperture
public import QM.WaveOperators.AngleLaw

/-!
# Removing the bound part before a velocity measurement

A single position detector at time `s` accepts the points satisfying
`‖q‖ ≥ R` and `q/s ∈ E`. This permits any measurable velocity set, even
one touching zero. A growing sublinear aperture rejects bound particles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Metric
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A
local notation "T" => Coulomb.hamiltonian A
local notation "hT" => Coulomb.closure_self_adjoint A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

@[simp] theorem bound_wave (x : H) :
    Coulomb.boundFilter A (wave A d x) = 0 :=
  (Spectral.diagonal_zero_iff T hT measurableSet_Iio _).mp
    (energy_nonnegative A d ⟨x, rfl⟩)

@[simp] theorem continuum_wave (x : H) :
    Coulomb.continuumFilter A (wave A d x) = wave A d x := by
  simpa only [bound_wave, zero_add] using Coulomb.filter_decomposition A (wave A d x)

@[simp] theorem back_bound (x : H) : back A d (Coulomb.boundFilter A x) = 0 := by
  rw [Coulomb.boundFilter, Coulomb.energyFilter, back_event A d measurableSet_Iio]
  exact (Spectral.diagonal_zero_iff K hK measurableSet_Iio _).mp
    ((P).free_energy_nonnegative _)

@[simp] theorem back_continuum (x : H) :
    back A d (Coulomb.continuumFilter A x) = back A d x := by
  have h := congrArg (back A d) (Coulomb.filter_decomposition A x)
  rwa [map_add, back_bound, zero_add] at h

theorem in_range_iff (x : H) :
    Coulomb.continuumFilter A x ∈ scatteringSpace A d ↔
      wave A d (back A d x) = Coulomb.continuumFilter A x := by
  rw [← reconstruct_iff, back_continuum]

theorem continuum_superposition (b x : H) :
    Coulomb.continuumFilter A (Coulomb.boundFilter A b + wave A d x) = wave A d x := by
  have hp := Projective.project_twice (Spectral.event_projection T hT (Iio 0)) b
  change Coulomb.boundFilter A (Coulomb.boundFilter A b) = Coulomb.boundFilter A b at hp
  have h := Coulomb.filter_decomposition A (Coulomb.boundFilter A b + wave A d x)
  rw [map_add, hp, bound_wave, add_zero] at h
  exact add_left_cancel h

/-- A Borel velocity readout with the central aperture removed. -/
def gatedEvent (R s : ℝ) (E : Set (Space 3)) := (ball 0 R)ᶜ ∩ flightEvent s E

theorem measurable_gatedEvent (R s : ℝ) {E : Set (Space 3)} (hE : MeasurableSet E) :
    MeasurableSet (gatedEvent R s E) :=
  measurableSet_ball.compl.inter (measurable_flightEvent s hE)

variable (x : H) {R : ℝ → ℝ}

theorem gated_strong_of_range (hx : Coulomb.continuumFilter A x ∈ scatteringSpace A d)
    (hr : Tendsto R atTop atTop) (hR : Tendsto (fun t => R t / t) atTop (𝓝 0))
    {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (atom A).U (-(d.time t))
      (detector (measurable_gatedEvent (R t) (d.time t) hE)
        (Coulomb.propagator A (d.time t) x))) atTop
      (𝓝 (wave A d ((P).velocityProjection hE (back A d x)))) := by
  have hc := tendsto_zero_iff_norm_tendsto_zero.mp (aperture_continuum_of_range A d x hx hr hR)
  have he := velocity_strong A d hE (back A d x)
  rw [(in_range_iff A d x).mp hx] at he
  rw [tendsto_iff_dist_tendsto_zero] at he ⊢
  have hb := hc.add he
  rw [add_zero] at hb
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hb
  refine (dist_triangle _ (Particle.heisenbergFlight (atom A) (d.time t) hE
    (Coulomb.continuumFilter A x)) _).trans (add_le_add ?_ le_rfl)
  rw [Particle.heisenbergFlight_apply, Dynamics.dist_map, dist_eq_norm]
  change ‖detector ((measurableSet_ball (x := (0 : Space 3)) (ε := R t)).compl.inter (measurable_flightEvent (d.time t) hE))
    (Coulomb.propagator A (d.time t) x) -
    detector (measurable_flightEvent (d.time t) hE)
      (Coulomb.propagator A (d.time t) (Coulomb.continuumFilter A x))‖ ≤ _
  rw [← detector_inter (measurable_flightEvent (d.time t) hE) measurableSet_ball.compl,
    ← map_sub]
  exact detector_le _ _

theorem gated_flight_of_range (hx : Coulomb.continuumFilter A x ∈ scatteringSpace A d)
    (hr : Tendsto R atTop atTop) (hR : Tendsto (fun t => R t / t) atTop (𝓝 0))
    {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density (Coulomb.propagator A (d.time t) x)).real
      (gatedEvent (R t) (d.time t) E)) atTop (𝓝 (((P).velocityLaw (back A d x)).real E)) := by
  simpa only [Dynamics.norm, detector_weight, norm_wave, Particle.velocityProjection_weight] using
    (gated_strong_of_range A d x hx hr hR hE).norm.pow 2

end QM.WaveOperators.Dollard
