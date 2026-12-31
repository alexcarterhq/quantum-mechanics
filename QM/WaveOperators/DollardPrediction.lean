module

public import QM.WaveOperators.DollardCompleteness

/-!
# All-state consequences of Coulomb asymptotic completeness

For any atomic preparation the continuum part has a unique free
asymptote at either end. The scattering matrix carries one to the
other. A sublinearly growing aperture separates bound and continuum
probabilities in a single large-time limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Metric QM.Coulomb
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction) (x : H)
local notation "P" => particle A

theorem norm_back : ‖back A d x‖ = ‖continuumFilter A x‖ := by
  rw [← norm_wave A d, reconstruct]

theorem velocity_mass :
    ((P).velocityLaw (back A d x)).real univ = ‖continuumFilter A x‖ ^ 2 := by
  rw [Particle.velocityLaw_mass, norm_back]

theorem continuum_asymptote (y : H) :
    Tendsto (fun t => ‖propagator A (d.time t) (continuumFilter A x) - reference A d t y‖)
      atTop (𝓝 0) ↔ y = back A d x := by
  rw [asymptote_iff]
  exact ⟨fun h => (wave A d).injective (h.trans (reconstruct A d x).symm),
    fun h => h ▸ reconstruct A d x⟩

/-- Even for states containing bound components, the two free asymptotes
of the continuum component are related by the same unitary. -/
theorem S_back : S A (back A .incoming x) = back A .outgoing x := by
  rw [S_apply, reconstruct, back_continuum]

theorem S_norm : ‖S A x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (S_unitary A) x

theorem energyS_unitary : energyS A ∈ unitary (H →L[ℂ] H) := by
  have he : energyS A = (offset A).U (-1) * S A * (offset A).U (-1) := by
    apply ContinuousLinearMap.ext
    exact energyS_apply A
  rw [he]
  exact (unitary _).mul_mem ((unitary _).mul_mem ((offset A).group.unitary _)
    (S_unitary A)) ((offset A).group.unitary _)

theorem S_probability (hx : ‖x‖ = 1) : IsProbabilityMeasure ((P).velocityLaw (S A x)) :=
  (P).velocityLaw_probability ((S_norm A x).trans hx)

theorem S_flight_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ B : Set (Space 3), MeasurableSet B →
      |(density (propagator A t (wave A .incoming x))).real (flightEvent t B) -
        ((P).velocityLaw (S A x)).real B| < ε := by
  have h := flight_uniform A .outgoing (S A x) hε
  rw [S_reconstruct] at h
  exact h

theorem S_flight {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density (propagator A t (wave A .incoming x))).real
      (flightEvent t E)) atTop (𝓝 (((P).velocityLaw (S A x)).real E)) := by
  have h := flight A .outgoing (S A x) hE
  rw [S_reconstruct] at h
  exact h

theorem S_velocity_strong {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => Particle.heisenbergFlight (atom A) t hE (wave A .incoming x))
      atTop (𝓝 (wave A .outgoing ((P).velocityProjection hE (S A x)))) := by
  have h := velocity_strong A .outgoing hE (S A x)
  rw [S_reconstruct] at h
  exact h

variable {R : ℝ → ℝ} (hr : Tendsto R atTop atTop)
  (hR : Tendsto (fun t => R t / t) atTop (𝓝 0))

include hr hR

theorem aperture_bound :
    Tendsto (fun t => inside (R t) (propagator A (d.time t) x) -
      propagator A (d.time t) (boundFilter A x)) atTop (𝓝 0) :=
  aperture_bound_of_range A d x (continuum_mem A d x) hr hR

theorem aperture_continuum :
    Tendsto (fun t => outside (R t) (propagator A (d.time t) x) -
      propagator A (d.time t) (continuumFilter A x)) atTop (𝓝 0) :=
  aperture_continuum_of_range A d x (continuum_mem A d x) hr hR

/-- Recover the bound projection strongly from the moving aperture. -/
theorem aperture_strong :
    Tendsto (fun t => propagator A (-(d.time t)) (inside (R t)
      (propagator A (d.time t) x))) atTop (𝓝 (boundFilter A x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine (tendsto_zero_iff_norm_tendsto_zero.mp (aperture_bound A d x hr hR)).congr'
    (Eventually.of_forall fun t => ?_)
  change _ = dist ((atom A).U (-(d.time t)) _) _
  rw [← (atom A).dist_map (d.time t), Dynamics.cancel', dist_eq_norm]
  rfl

theorem aperture_weight :
    Tendsto (fun t => (density (propagator A (d.time t) x)).real (ball 0 (R t)))
      atTop (𝓝 (‖boundFilter A x‖ ^ 2)) := by
  have h := (aperture_strong A d x hr hR).norm.pow 2
  simpa only [propagator, Spectral.norm_evolve, inside, detector_weight] using h

theorem ionization :
    Tendsto (fun t => (density (propagator A (d.time t) x)).real (ball 0 (R t))ᶜ)
      atTop (𝓝 (‖continuumFilter A x‖ ^ 2)) := by
  have h := (aperture_weight A d x hr hR).const_sub (‖x‖ ^ 2)
  rw [show ‖x‖ ^ 2 - ‖boundFilter A x‖ ^ 2 = ‖continuumFilter A x‖ ^ 2 by
    rw [← filter_weights A x, add_sub_cancel_left]] at h
  simpa only [measureReal_compl measurableSet_ball, density_mass, propagator,
    Spectral.norm_evolve] using h

theorem gated_strong {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (atom A).U (-(d.time t))
      (detector (measurable_gatedEvent (R t) (d.time t) hE)
        (propagator A (d.time t) x))) atTop
      (𝓝 (wave A d ((P).velocityProjection hE (back A d x)))) :=
  gated_strong_of_range A d x (continuum_mem A d x) hr hR hE

theorem gated_flight {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density (propagator A (d.time t) x)).real
      (gatedEvent (R t) (d.time t) E)) atTop (𝓝 (((P).velocityLaw (back A d x)).real E)) :=
  gated_flight_of_range A d x (continuum_mem A d x) hr hR hE

end QM.WaveOperators.Dollard
