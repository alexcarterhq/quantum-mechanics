module

public import QM.Coulomb.Localization

/-!
# Ionization and an operational measurement of the continuum weight
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open WaveOperators Metric
local notation "X" => SpaceDHilbertSpace 3

abbrev inside (R : ℝ) : X →L[ℂ] X :=
  detector (s := ball 0 R) measurableSet_ball

theorem inside_add_outside (R : ℝ) (x : X) : inside R x + outside R x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (inside R x) (outside R x),
    detector_ae (s := ball 0 R) measurableSet_ball x,
    detector_ae (s := (ball 0 R)ᶜ) measurableSet_ball.compl x] with y ha hi ho
  rw [ha, Pi.add_apply]
  change detector (s := ball 0 R) measurableSet_ball x y +
    detector (s := (ball 0 R)ᶜ) measurableSet_ball.compl x y = _
  rw [hi,ho]
  by_cases h : y ∈ ball (0 : Space 3) R <;> simp [h]

variable (H : HydrogenAtom 3) (x : X)

/-- First specify a sufficiently large radius. The required time
threshold can depend on that radius. -/
abbrev lateAperture : Filter (ℝ × ℝ) := atTop.curry (cocompact ℝ)

/-- A large aperture at late times recovers the entire evolving
negative-energy component in the L² norm. -/
theorem measured_bound :
    Tendsto (fun p : ℝ × ℝ => inside p.1 (propagator H p.2 x) -
      propagator H p.2 (boundFilter H x)) lateAperture (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [lateAperture, eventually_curry_iff]
  filter_upwards [bound_tight H x (half_pos hε)] with R hR
  have h := local_continuum H x (E := ball 0 R) measurableSet_ball isBounded_ball
  filter_upwards [Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)] with t ht
  let y := propagator H t (boundFilter H x)
  let z := propagator H t (continuumFilter H x)
  have he : inside R (propagator H t x) - y = inside R z - outside R y := by
    rw [← propagate_split H x t, map_add]
    change inside R y + inside R z - y = _
    nth_rw 2 [← inside_add_outside R y]
    abel
  rw [dist_zero_right] at ht
  rw [dist_zero_right]
  change ‖inside R (propagator H t x) - y‖ < ε
  rw [he]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add ht (hR t)).trans_eq (add_halves ε))

theorem measured_bound_weight :
    Tendsto (fun p : ℝ × ℝ => (density (propagator H p.2 x)).real (ball 0 p.1))
      lateAperture (𝓝 (‖boundFilter H x‖ ^ 2)) := by
  have ht : Tendsto (fun p : ℝ × ℝ => ‖inside p.1 (propagator H p.2 x)‖)
      lateAperture (𝓝 ‖boundFilter H x‖) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (measured_bound H x) ε hε] with p hp
    rw [dist_zero_right] at hp
    rw [Real.dist_eq]
    have he := abs_norm_sub_norm_le (inside p.1 (propagator H p.2 x))
      (propagator H p.2 (boundFilter H x))
    rw [show ‖propagator H p.2 (boundFilter H x)‖ = ‖boundFilter H x‖ from
      Spectral.norm_evolve _ _ _ _ _] at he
    exact he.trans_lt hp
  simpa only [inside,detector_weight] using ht.pow 2

/-- Probability of escape, measured outside sufficiently large balls
at sufficiently late times, equals the continuum spectral weight. -/
theorem ionization_probability :
    Tendsto (fun p : ℝ × ℝ => (density (propagator H p.2 x)).real (ball 0 p.1)ᶜ)
      lateAperture (𝓝 (‖continuumFilter H x‖ ^ 2)) := by
  have hl := (measured_bound_weight H x).const_sub (‖x‖ ^ 2)
  rw [show ‖x‖ ^ 2 - ‖boundFilter H x‖ ^ 2 = ‖continuumFilter H x‖ ^ 2 by
    rw [← filter_weights H x,add_sub_cancel_left]] at hl
  simpa only [measureReal_compl measurableSet_ball, density_mass,propagator,
    Spectral.norm_evolve] using hl

end QM.Coulomb
