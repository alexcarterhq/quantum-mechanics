module

public import QM.WaveOperators.DollardProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scattering with Coulomb asymptotic phases

The two isometries have adjoints recovering the corresponding free
asymptotes. On an incoming state the scattering operator gives the
outgoing amplitude whenever that outgoing asymptote exists.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A
local notation "U₀" => Particle.reference (particle A) 3
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

/-- The adjoint extracts a modified asymptote on its wave range. -/
abbrev back : H →L[ℂ] H := (wave A d).toContinuousLinearMap.adjoint

theorem back_inner (x y : H) : ⟪back A d y, x⟫_ℂ = ⟪y, wave A d x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

@[simp] theorem back_apply (x : H) : back A d (wave A d x) = x := by
  apply ext_inner_right ℂ
  intro y
  rw [back_inner, LinearIsometry.inner_map_map]

theorem reconstruct_iff (y : H) : wave A d (back A d y) = y ↔ y ∈ scatteringSpace A d := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨x, rfl⟩
    change wave A d (back A d (wave A d x)) = wave A d x
    rw [back_apply]

theorem back_defect (y : H) :
    ‖y - wave A d (back A d y)‖ ^ 2 = ‖y‖ ^ 2 - ‖back A d y‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), ← back_inner, inner_self_eq_norm_sq, norm_wave]
  ring

theorem back_norm_le (y : H) : ‖back A d y‖ ≤ ‖y‖ := by
  nlinarith [back_defect A d y, sq_nonneg ‖y - wave A d (back A d y)‖,
    norm_nonneg y, norm_nonneg (back A d y)]

theorem back_norm_eq_iff (y : H) : ‖back A d y‖ = ‖y‖ ↔ y ∈ scatteringSpace A d := by
  rw [← reconstruct_iff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg y), eq_comm (a := _ ^ 2),
    ← sub_eq_zero, ← back_defect, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

theorem back_intertwines (r : ℝ) (y : H) :
    back A d ((atom A).U r y) = (U₀).U r (back A d y) := by
  apply ext_inner_right ℂ
  intro x
  rw [back_inner, ← (atom A).inner (-r), Dynamics.cancel, intertwines, ← back_inner,
    ← (U₀).inner (-r) ((U₀).U r _), Dynamics.cancel]

theorem back_event {E : Set ℝ} (hE : MeasurableSet E) (y : H) :
    back A d (Spectral.event (Coulomb.hamiltonian A) (Coulomb.closure_self_adjoint A) E y) =
      Spectral.event K hK E (back A d y) := by
  have h₁ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (Spectral.event_projection (Coulomb.hamiltonian A) (Coulomb.closure_self_adjoint A) E).isSelfAdjoint
  have h₂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (Spectral.event_projection K hK E).isSelfAdjoint
  apply ext_inner_right ℂ
  intro z
  rw [back_inner]
  refine (h₁ y (wave A d z)).trans (Eq.trans ?_ (h₂ (back A d y) z).symm)
  change ⟪y, Spectral.event (Coulomb.hamiltonian A) (Coulomb.closure_self_adjoint A) E
    (wave A d z)⟫_ℂ = ⟪back A d y, Spectral.event K hK E z⟫_ℂ
  rw [event A d hE, back_inner]

theorem flight_in_range {y : H} (hy : y ∈ scatteringSpace A d)
    {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density (Coulomb.propagator A (d.time t) y)).real
      (flightEvent (d.time t) E)) atTop (𝓝 (((P).velocityLaw (back A d y)).real E)) := by
  have h := flight A d (back A d y) hE
  rwa [(reconstruct_iff A d y).mpr hy] at h

/-- Incoming free amplitude to outgoing free amplitude in the log-time convention. -/
def S : H →L[ℂ] H := (back A .outgoing).comp (wave A .incoming).toContinuousLinearMap

theorem S_apply (x : H) : S A x = back A .outgoing (wave A .incoming x) := rfl

theorem S_star (x : H) : star (S A) x = back A .incoming (wave A .outgoing x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, S, ContinuousLinearMap.adjoint_comp,
    back, ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem S_amplitude (x y : H) :
    ⟪y, S A x⟫_ℂ = ⟪wave A .outgoing y, wave A .incoming x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem S_defect (x : H) :
    ‖wave A .incoming x - wave A .outgoing (S A x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖S A x‖ ^ 2 := by
  rw [S_apply, back_defect, norm_wave]

theorem S_commutes (t : ℝ) (x : H) : S A ((U₀).U t x) = (U₀).U t (S A x) := by
  rw [S_apply, S_apply, ← intertwines, back_intertwines]

theorem S_event {E : Set ℝ} (hE : MeasurableSet E) (x : H) :
    S A (Spectral.event K hK E x) = Spectral.event K hK E (S A x) := by
  rw [S_apply, S_apply, ← event A .incoming hE, back_event A .outgoing hE]

theorem S_unitary_of_eq (h : scatteringSpace A .outgoing = scatteringSpace A .incoming) :
    S A ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change star (S A) (S A x) = x
    have hm : wave A .incoming x ∈ scatteringSpace A .outgoing := h.symm ▸ ⟨x, rfl⟩
    rw [S_star, S_apply, (reconstruct_iff A .outgoing _).mpr hm, back_apply]
  · apply ContinuousLinearMap.ext
    intro x
    change S A (star (S A) x) = x
    have hm : wave A .outgoing x ∈ scatteringSpace A .incoming := h ▸ ⟨x, rfl⟩
    rw [S_apply, S_star, (reconstruct_iff A .incoming _).mpr hm, back_apply]

theorem S_probability_iff {x : H} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure ((P).velocityLaw (S A x)) ↔
      wave A .incoming x ∈ scatteringSpace A .outgoing := by
  have : IsFiniteMeasure ((P).velocityLaw (S A x)) := by
    unfold Particle.velocityLaw
    infer_instance
  rw [isProbabilityMeasure_iff_real, (P).velocityLaw_mass, ← one_pow 2,
    sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← back_norm_eq_iff, norm_wave, hx, S_apply]

theorem S_flight_iff (x : H) :
    (∀ E : Set (Space 3), MeasurableSet E →
      Tendsto (fun t => (density ((atom A).U t (wave A .incoming x))).real
        (flightEvent t E)) atTop (𝓝 (((P).velocityLaw (S A x)).real E))) ↔
    wave A .incoming x ∈ scatteringSpace A .outgoing := by
  constructor
  · intro h
    have ht := h univ MeasurableSet.univ
    simp only [flightEvent, preimage_univ, density_mass, Dynamics.norm, norm_wave,
      Particle.velocityLaw_mass] at ht
    have he : ‖S A x‖ ^ 2 = ‖x‖ ^ 2 := tendsto_nhds_unique ht tendsto_const_nhds
    rw [← back_norm_eq_iff, norm_wave]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  · intro h E hE
    exact flight_in_range A .outgoing h hE

/-- The energy-dependent convention acts with a fixed phase on both
sides of the scattering operator. -/
def energyS : H →L[ℂ] H :=
  (energyWave A .outgoing).toContinuousLinearMap.adjoint.comp
    (energyWave A .incoming).toContinuousLinearMap

theorem energyS_apply (x : H) :
    energyS A x = (offset A).U (-1) (S A ((offset A).U (-1) x)) := by
  apply ext_inner_right ℂ
  intro y
  change ⟪(energyWave A .outgoing).toContinuousLinearMap.adjoint (energyWave A .incoming x), y⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left, ← (offset A).inner 1 ((offset A).U (-1) _),
    Dynamics.cancel', S_apply, back_inner]
  rfl

end QM.WaveOperators.Dollard
