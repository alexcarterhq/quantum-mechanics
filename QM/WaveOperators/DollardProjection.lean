module

public import QM.WaveOperators.DollardVelocity
public import QM.WaveOperators.VelocityProjection

/-!
# Coulomb time-of-flight projections

Pull the moving detector back with the actual Coulomb propagator. The
projected vector converges on each wave range, including for events
of probability zero. Reading kinetic energy gives the exact Coulomb
energy projection on that range.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A

variable {E : Set (Space 3)}

theorem profile_detector (t : ℝ) (hE : MeasurableSet E) (u : H) :
    detector hE (profile A d u t) = profile A d (detector hE u) t := by
  apply Lp.ext
  unfold profile
  filter_upwards [detector_ae hE ((modifier A).U (d.time (Real.log t)) u),
    modifier_ae A (d.time (Real.log t)) u, modifier_ae A (d.time (Real.log t)) (detector hE u),
    detector_ae hE u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hξ : ξ ∈ E
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, h₂]
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, mul_zero]

theorem screened_detector {t : ℝ} (ht : 0 < t) (hE : MeasurableSet E) (x : H) :
    detector (measurable_flightEvent (d.time t) hE) (screened A d t x) =
      screened A d t ((P).velocityProjection hE x) := by
  rw [screened_eq A d ht, screened_eq A d ht, (P).fourier_velocityProjection,
    (P).screen_detector _ hE, profile_detector]

theorem projection_error {t : ℝ} (ht : 0 < t) (hE : MeasurableSet E) (x u v : H) :
    ‖detector (measurable_flightEvent (d.time t) hE) u - v‖ ≤
      ‖u - screened A d t x‖ + ‖v - screened A d t ((P).velocityProjection hE x)‖ := by
  let D := detector (measurable_flightEvent (d.time t) hE)
  refine (norm_sub_le_norm_sub_add_norm_sub (D u) (D (screened A d t x)) v).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact detector_le _ _
  · rw [norm_sub_rev, ← screened_detector A d ht hE]

theorem velocity_strong (hE : MeasurableSet E) (x : H) :
    Tendsto (fun t => Particle.heisenbergFlight (atom A) (d.time t) hE (wave A d x))
      atTop (𝓝 (wave A d ((P).velocityProjection hE x))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hb := (screen_limit A d x).add (screen_limit A d ((P).velocityProjection hE x))
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Particle.heisenbergFlight_apply, ← (atom A).dist_map (d.time t), Dynamics.cancel',
    dist_eq_norm]
  exact projection_error A d ht hE x _ _

theorem velocity_possible (hE : MeasurableSet E) (x : H) (hp : 0 < ((P).velocityLaw x).real E) :
    ∀ᶠ t in atTop, 0 < Projective.weight
      (Particle.heisenbergFlight (atom A) (d.time t) hE) (wave A d x) := by
  simp only [Particle.heisenbergFlight_weight]
  exact (flight A d x hE).eventually (lt_mem_nhds hp)

private theorem normalized_limit {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {W : Y →ₗᵢ[ℂ] Y} {B : Y →L[ℂ] Y} {z : Y} (hp : 0 < Projective.weight B z)
    {f : ℝ → Y} (ht : Tendsto f atTop (𝓝 (W (B z)))) :
    Tendsto (fun t => ‖f t‖⁻¹ • f t) atTop (𝓝 (W (Projective.select B z hp))) := by
  have hn : ‖W (B z)‖ ≠ 0 := by
    rw [W.norm_map]
    intro h
    rw [Projective.weight, h, zero_pow (by decide : 2 ≠ 0)] at hp
    exact lt_irrefl _ hp
  have he := (ht.norm.inv₀ hn).smul ht
  rw [W.norm_map] at he
  have hs (c : ℝ) (w : Y) : W (c • w) = c • W w :=
    W.toContinuousLinearMap.map_smul_of_tower c w
  unfold Projective.select
  erw [hs]
  exact he

/-- Convergence of the selected state, normalized for every sufficiently
late detection by `velocity_possible`. -/
theorem velocity_select (hE : MeasurableSet E) (x : H) (hp : 0 < ((P).velocityLaw x).real E) :
    Tendsto (fun t =>
      let y := Particle.heisenbergFlight (atom A) (d.time t) hE (wave A d x)
      ‖y‖⁻¹ • y)
      atTop (𝓝 (wave A d (Projective.select ((P).velocityProjection hE) x
        (by rw [Projective.weight, (P).velocityProjection_weight]; exact hp)))) := by
  exact normalized_limit (W := wave A d) (B := (P).velocityProjection hE)
    (z := x) (by rw [Projective.weight, (P).velocityProjection_weight]; exact hp)
    (velocity_strong A d hE x)

theorem energy_from_velocity (x : H) :
    ((P).velocityLaw x).map (P).kinetic =
      (Spectral.resolution (Coulomb.hamiltonian A) (Coulomb.closure_self_adjoint A)).diagonalMeasure
        (wave A d x) := by
  rw [diagonalMeasure, (P).energy_from_velocity]

/-- The physical energy projection is recovered directly from a position
measurement of `m‖q/s‖²/2` in the corresponding asymptote. -/
theorem flight_energy_strong {B : Set ℝ} (hB : MeasurableSet B) (x : H) :
    Tendsto (fun t => Particle.heisenbergFlight (atom A) (d.time t)
      (hB.preimage ((P).kinetic_measurable 3)) (wave A d x)) atTop
      (𝓝 (Spectral.event (Coulomb.hamiltonian A) (Coulomb.closure_self_adjoint A)
        B (wave A d x))) := by
  rw [event A d hB, ← (P).velocityProjection_energy 3 hB]
  exact velocity_strong A d _ x

end QM.WaveOperators.Dollard
