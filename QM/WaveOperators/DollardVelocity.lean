module

public import QM.WaveOperators.DollardScale
import Mathlib.Tactic.Linarith

/-!
# Velocity readout for Coulomb scattering states

At signed time `s = σ t` the comparison screen already has exactly
the free velocity law for `q/s`. The error of replacing the physical
trajectory by this screen is small in norm. This controls all Borel
events simultaneously and provides a rate on the test family.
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
local notation "U₀" => Particle.reference (particle A) 3

/-- The comparison screen acts on position-space input. -/
def screened (t : ℝ) : H →L[ℂ] H :=
  ((U₀).U (d.time t)).comp (((chirp 3).U (-(P).flight (d.time t))).comp
    ((F).symm.toLinearIsometry.toContinuousLinearMap.comp
      (((modifier A).U (d.time (Real.log t))).comp
        (F).toLinearIsometry.toContinuousLinearMap)))

theorem screened_apply (t : ℝ) (x : H) :
    screened A d t x = (U₀).U (d.time t) (prepare A d t (profile A d (F x) t)) := rfl

theorem screened_eq {t : ℝ} (ht : 0 < t) (x : H) :
    screened A d t x = (P).screen 3 (d.time_ne ht) (profile A d (F x) t) :=
  prepare_screen A d ht _

theorem screened_norm (t : ℝ) (x : H) : ‖screened A d t x‖ = ‖x‖ := by
  simp only [screened_apply, prepare, profile, Dynamics.norm, LinearIsometryEquiv.norm_map]

theorem screened_dist (t : ℝ) (x y : H) :
    dist (screened A d t x) (screened A d t y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, screened_norm, dist_eq_norm]

theorem profile_density (t : ℝ) (u : H) : density (profile A d u t) = density u := by
  apply withDensity_congr_ae
  filter_upwards [modifier_ae A (d.time (Real.log t)) u] with ξ hξ
  rw [profile, hξ, norm_mul, norm_phase, one_mul]

theorem screened_weight {t : ℝ} (ht : 0 < t) {E : Set (Space 3)} (hE : MeasurableSet E)
    (x : H) : (density (screened A d t x)).real (flightEvent (d.time t) E) =
      ((P).velocityLaw x).real E := by
  rw [screened_eq A d ht, ← detector_weight (measurable_flightEvent (d.time t) hE),
    (P).screen_detector _ hE, (P).screen_norm, detector_weight, profile_density,
    (P).velocityLaw_real hE]

theorem Test.screen_error (u : Test) {t : ℝ} (ht : 0 < t) :
    ‖(atom A).U (d.time t) (wave A d u.state) - screened A d t u.state‖ ≤
      u.cost A * tail t := by
  rw [← dist_eq_norm, ← (atom A).dist_map (-(d.time t)), Dynamics.cancel,
    dist_eq_norm, screened_apply, u.fourier_state]
  exact u.trajectory_error A d (u.trajectory_limit A d) ht

theorem Test.screen_limit (u : Test) :
    Tendsto (fun t => ‖(atom A).U (d.time t) (wave A d u.state) - screened A d t u.state‖)
      atTop (𝓝 0) := by
  have hb := tail_limit.const_mul (u.cost A)
  rw [mul_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ ht => u.screen_error A d ht)

/-- Extend norm comparison with the screen from tests to all states. -/
theorem screen_limit_of_test (D : Dynamics H) (W : H →ₗᵢ[ℂ] H)
    (h : ∀ u : Test, Tendsto (fun t => ‖D.U (d.time t) (W u.state) - screened A d t u.state‖)
      atTop (𝓝 0)) (x : H) :
    Tendsto (fun t => ‖D.U (d.time t) (W x) - screened A d t x‖) atTop (𝓝 0) := by
  have hs (u : H) (hu : u ∈ Submodule.span ℂ (range Test.state)) :
      Tendsto (fun t => D.U (d.time t) (W u) - screened A d t u) atTop (𝓝 0) := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, rfl⟩ := hu
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (h v)
    | zero => simp
    | add u v _ _ hu hv =>
      simpa only [map_add, add_sub_add_comm, add_zero] using hu.add hv
    | smul c u _ hu =>
      simpa only [map_smul, smul_sub, smul_zero] using hu.const_smul c
  have hd : x ∈ closure (Submodule.span ℂ (range Test.state) : Set H) := by
    change x ∈ (Submodule.span ℂ (range Test.state)).topologicalClosure
    rw [Test.dense]
    trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
  have ht := Metric.tendsto_nhds.mp (hs u hu) (ε / 3) (by positivity)
  filter_upwards [ht] with t ht'
  rw [dist_zero_right, ← dist_eq_norm] at ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
  refine lt_of_le_of_lt (dist_triangle _ (D.U (d.time t) (W u)) _) ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (screened A d t u) _)) ?_
  rw [screened_dist, dist_comm u x, Dynamics.dist_map, W.isometry.dist_eq]
  linarith

theorem screen_limit (x : H) :
    Tendsto (fun t => ‖(atom A).U (d.time t) (wave A d x) - screened A d t x‖)
      atTop (𝓝 0) :=
  screen_limit_of_test A d (atom A) (wave A d) (Test.screen_limit A d) x

variable {E : Set (Space 3)}

theorem flight_error {t : ℝ} (ht : 0 < t) (hE : MeasurableSet E) (x u : H) :
    |(density u).real (flightEvent (d.time t) E) - ((P).velocityLaw x).real E| ≤
      (‖u‖ + ‖x‖) * ‖u - screened A d t x‖ := by
  rw [← screened_weight A d ht hE]
  have h := density_diff_le (measurable_flightEvent (d.time t) hE) u (screened A d t x)
  rwa [screened_norm] at h

/-- The finite-time bound on a test state is uniform over all events. -/
theorem Test.flight_error (u : Test) {t : ℝ} (ht : 0 < t) (hE : MeasurableSet E) :
    |(density (Coulomb.propagator A (d.time t) (wave A d u.state))).real
      (flightEvent (d.time t) E) - ((P).velocityLaw u.state).real E| ≤
      2 * ‖u.state‖ * (u.cost A * tail t) := by
  refine (Dollard.flight_error A d ht hE u.state
    ((atom A).U (d.time t) (wave A d u.state))).trans ?_
  rw [Dynamics.norm, norm_wave, ← two_mul]
  exact mul_le_mul_of_nonneg_left (u.screen_error A d ht) (by positivity)

/-- Uniform convergence on Borel sets, for every asymptotic input. -/
theorem flight_uniform (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ B : Set (Space 3), MeasurableSet B →
      |(density (Coulomb.propagator A (d.time t) (wave A d x))).real
        (flightEvent (d.time t) B) - ((P).velocityLaw x).real B| < ε := by
  have hb := (screen_limit A d x).const_mul (‖x‖ + ‖x‖)
  rw [mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with t ht ht₀
  intro B hB
  refine (flight_error A d ht₀ hB x ((atom A).U (d.time t) (wave A d x))).trans_lt ?_
  rw [Dynamics.norm, norm_wave]
  exact ht

theorem flight (x : H) (hE : MeasurableSet E) :
    Tendsto (fun t => (density (Coulomb.propagator A (d.time t) (wave A d x))).real
      (flightEvent (d.time t) E)) atTop (𝓝 (((P).velocityLaw x).real E)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [flight_uniform A d x hε] with t ht
  rw [Real.dist_eq]
  exact ht E hE

theorem energyWave_flight (x : H) (hE : MeasurableSet E) :
    Tendsto (fun t => (density (Coulomb.propagator A (d.time t) (energyWave A d x))).real
      (flightEvent (d.time t) E)) atTop (𝓝 (((P).velocityLaw x).real E)) := by
  have h := flight A d ((offset A).U (d.time 1) x) hE
  rw [offset_velocityLaw] at h
  exact h

end QM.WaveOperators.Dollard
