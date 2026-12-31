module

public import QM.Coulomb.LocalCompact
public import QM.Coulomb.ReturnLimit
public import QM.Spectral.GraphDecay

/-!
# Asymptotic escape from bounded regions in the three-dimensional Coulomb problem
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open WaveOperators
local notation "X" => SpaceDHilbertSpace 3
variable (H : HydrogenAtom 3) (x : X) {E : Set (Space 3)}
variable (hE : MeasurableSet E) (he : Bornology.IsBounded E)

include he in
theorem detector_graph_compact : Spectral.GraphCompact (hamiltonian H) (detector hE) :=
  fun u _ _ ha hb => detector_compact H hE he u ha hb

include he in
/-- Strong escape in the local L² norm. Both time directions and
the continuum of all three signs of the coupling are covered. -/
theorem local_continuum :
    Tendsto (fun t => detector hE (propagator H t (continuumFilter H x)))
      (cocompact ℝ) (𝓝 0) :=
  Spectral.event_graph_decay _ (closure_self_adjoint H) ℏ
    (detector_graph_compact H hE he) (Set.Ici 0) (continuum_filter_ac H) x

theorem propagate_split (t : ℝ) :
    propagator H t (boundFilter H x) + propagator H t (continuumFilter H x) =
      propagator H t x := by rw [← map_add,filter_decomposition]

include he in
theorem local_asymptote :
    Tendsto (fun t => detector hE (propagator H t x) -
      detector hE (propagator H t (boundFilter H x))) (cocompact ℝ) (𝓝 0) := by
  refine (local_continuum H x hE he).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← propagate_split H x, map_add, add_sub_cancel_left]

include hE he in
theorem escape_probability :
    Tendsto (fun t => (density (propagator H t (continuumFilter H x))).real E)
      (cocompact ℝ) (𝓝 0) := by
  have hl := (local_continuum H x hE he).norm.pow 2
  simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), detector_weight] using hl

include hE he in
theorem repulsive_escape (hk : H.k ≤ 0) :
    Tendsto (fun t => (density (propagator H t x)).real E) (cocompact ℝ) (𝓝 0) := by
  have hl := filter_decomposition H x
  rw [repulsive_bound_zero H x hk,zero_add] at hl
  simpa only [hl] using escape_probability H x hE he

include he in
/-- Viewed through a bounded aperture, the returning packet converges
in norm to the initial bound component. -/
theorem local_return :
    Tendsto (fun n => detector hE (propagator H (lateTime H n) x)) atTop
      (𝓝 (detector hE (boundFilter H x))) := by
  have hb := ((detector hE).continuous.tendsto _).comp (late_bound_return H x)
  have hc := (local_continuum H x hE he).comp ((lateTime_tendsto H).mono_right
    atTop_le_cocompact)
  simpa only [Function.comp_apply,add_zero,← map_add,filter_decomposition] using hb.add hc

include hE he in
theorem local_return_probability :
    Tendsto (fun n => (density (propagator H (lateTime H n) x)).real E)
      atTop (𝓝 ((density (boundFilter H x)).real E)) := by
  simpa only [detector_weight] using (local_return H x hE he).norm.pow 2

end QM.Coulomb
