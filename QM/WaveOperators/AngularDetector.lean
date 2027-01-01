module

public import QM.WaveOperators.AngularSobolev

/-!
# Angular scattering read by velocity and position detectors

Each detector integral retains the interference of all angular modes.
Finite partial-wave approximations control every measurable aperture by
one error bound. The angular cutoff and the observation time may go to
infinity independently.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology

namespace QM.WaveOperators.Dollard.Angular

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) {B : Set (Space 3)}
local notation "P" => particle A

/-- The asymptotic probability of a velocity event for unit incoming norm. -/
def readout (x : H) (B : Set (Space 3)) : ℝ :=
  ((P).velocityLaw (stationaryS A x)).real B

theorem readout_total (x : H) : readout A x univ = ‖x‖ ^ 2 := by
  rw [readout,Particle.velocityLaw_mass,stationaryS_norm]

theorem finite_readout {ι : Type*} (s : Finset ι) (degree : ι → ℕ) (x : ι → H)
    (hx : ∀ i ∈ s, x i ∈ sector A (degree i)) (hB : MeasurableSet B) :
    readout A (∑ i ∈ s, x i) B = ∫ ξ in (P).velocity ⁻¹' B,
      ‖∑ i ∈ s, Rutherford.partialS (sommerfeld A (waveNumber ξ)) (degree i) * F (x i) ξ‖ ^ 2 := by
  rw [readout,Particle.velocityLaw_real _ hB,density_real _ (hB.preimage ((P).velocity_measurable 3))]
  exact integral_congr_ae (ae_restrict_of_ae ((finite_packet A s degree x hx).mono
    (fun _ h => congrArg (fun z => ‖z‖ ^ 2) h)))

theorem sobolev_readout {s : ℕ} (hs : 1 ≤ s) {x : H} (hx : Sobolev A s x)
    (hB : MeasurableSet B) :
    readout A x B = ∫ ξ in (P).velocity ⁻¹' B,
      ‖∑' l, Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F (component A l x) ξ‖ ^ 2 := by
  rw [readout,Particle.velocityLaw_real _ hB,density_real _ (hB.preimage ((P).velocity_measurable 3))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (scattered_ae A hs hx)] with ξ h
  rw [h.tsum_eq]

/-- The ordinary finite quadrature, including interference. -/
def truncated (N : ℕ) (x : H) (B : Set (Space 3)) : ℝ :=
  ∫ ξ in (P).velocity ⁻¹' B,
    ‖∑ l ∈ Finset.range N, Rutherford.partialS (sommerfeld A (waveNumber ξ)) l *
      F (component A l x) ξ‖ ^ 2

theorem truncated_eq (N : ℕ) (x : H) (hB : MeasurableSet B) :
    truncated A N x B = readout A (cutoff A N x) B :=
  (finite_readout A (Finset.range N) id (fun l => component A l x)
    (fun l _ => component_mem A l x) hB).symm

theorem truncated_error (N : ℕ) (x : H) (hB : MeasurableSet B) :
    |readout A x B - truncated A N x B| ≤ 2 * ‖x‖ * ‖x - cutoff A N x‖ := by
  rw [truncated_eq A N x hB,readout,readout,Particle.velocityLaw_real _ hB,
    Particle.velocityLaw_real _ hB]
  refine (density_diff_le (hB.preimage ((P).velocity_measurable 3)) _ _).trans ?_
  rw [← map_sub,← map_sub,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,stationaryS_norm,stationaryS_norm,stationaryS_norm,two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (cutoff_le A N x) _) (norm_nonneg _)

theorem truncated_sobolev_error (N : ℕ) {s : ℕ} {x : H} (hx : Sobolev A s x)
    (hB : MeasurableSet B) :
    |readout A x B - truncated A N x B| ≤
      2 * ‖x‖ * (Real.sqrt (moment A s x) / ((N : ℝ)+1) ^ s) :=
  (truncated_error A N x hB).trans
    (mul_le_mul_of_nonneg_left (cutoff_error A N hx) (by positivity))

theorem truncated_uniform (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ B : Set (Space 3), MeasurableSet B →
      |readout A x B - truncated A N x B| < ε := by
  have h := ((tendsto_const_nhds (x := x)).sub (cutoff_tendsto A x)).norm.const_mul (2 * ‖x‖)
  rw [sub_self,norm_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with N hN
  exact fun _ hB => (truncated_error A N x hB).trans_lt hN

/-- Actual positive-time position experiment, before taking any limit. -/
def observation (t : ℝ) (x : H) (B : Set (Space 3)) : ℝ :=
  (density (Coulomb.propagator A t (stationaryWave A .incoming x))).real (flightEvent t B)

theorem observation_uniform (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ B : Set (Space 3), MeasurableSet B →
      |observation A t x B - readout A x B| < ε := by
  have h := flight_uniform A .outgoing ((scaleShift A 4).U 1 (stationaryS A x)) hε
  unfold observation stationaryWave
  rw [← scaledS_reconstruct]
  filter_upwards [h] with t ht
  intro B hB
  specialize ht B hB
  rw [scaleShift_velocityLaw] at ht
  exact ht

/-- A single time threshold and a single angular cutoff work simultaneously
for every measurable detector, including a time-dependent aperture. -/
theorem observation_approximation (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ K : ℕ, ∀ t ≥ T, ∀ N ≥ K, ∀ B : Set (Space 3), MeasurableSet B →
      |observation A t x B - truncated A N x B| < ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((observation_uniform A x (half_pos hε)).and (eventually_gt_atTop 0))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (truncated_uniform A x (half_pos hε))
  refine ⟨T,(hT T le_rfl).2,K,fun t ht N hN B hB => ?_⟩
  refine (abs_sub_le _ (readout A x B) _).trans_lt ?_
  exact (add_lt_add ((hT t ht).1 B hB) (hK N hN B hB)).trans_eq (add_halves ε)

end QM.WaveOperators.Dollard.Angular
