module

public import QM.WaveOperators.DollardCook
import Mathlib.Tactic.Linarith

/-!
# Strong Dollard wave operators for three-dimensional Coulomb dynamics

Both signs of the Coulomb coupling are allowed. The incoming and
outgoing comparisons converge on the entire reference Hilbert space.
The limits are complex-linear isometries. Surjectivity is not required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction)

private theorem converges_span (x : H) (hx : x ∈ Submodule.span ℂ (range Test.state)) :
    ∃ y, Tendsto (fun t => compare A d t x) atTop (𝓝 y) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨y, hy⟩ := u.trajectory_converges A d
    exact ⟨y, u.comparison_converges A d hy⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by simpa only [map_add] using ha.add hb⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c • a, by simpa only [map_smul] using ha.const_smul c⟩

/-- Strong convergence for every initial vector, with no restriction
on its velocity support. -/
theorem exists_limit (x : H) : ∃ y, Tendsto (fun t => compare A d t x) atTop (𝓝 y) := by
  have hd : x ∈ closure (Submodule.span ℂ (range Test.state) : Set H) := by
    change x ∈ (Submodule.span ℂ (range Test.state)).topologicalClosure
    rw [Test.dense]
    trivial
  change ∃ y, map (fun t => compare A d t x) atTop ≤ 𝓝 y
  rw [← cauchy_iff_exists_le_nhds, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.mp hd (ε / 4) (by positivity)
  obtain ⟨v, hv⟩ := converges_span A d u hu
  refine ⟨Metric.ball v (ε / 2), ?_, ?_⟩
  · rw [Filter.mem_map]
    filter_upwards [Metric.tendsto_nhds.mp hv (ε / 4) (by positivity)] with t ht
    change dist (compare A d t x) v < ε / 2
    refine lt_of_le_of_lt (dist_triangle _ (compare A d t u) _) ?_
    rw [compare_dist]
    linarith
  · intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    exact lt_of_le_of_lt (dist_triangle_right _ _ v) (by linarith)

/-- The Dollard isometry from free position-space initial states to
interacting position-space initial states. -/
def wave : H →ₗᵢ[ℂ] H where
  toFun x := (exists_limit A d x).choose
  map_add' x y := tendsto_nhds_unique (exists_limit A d (x+y)).choose_spec
    (by simpa only [map_add] using
      (exists_limit A d x).choose_spec.add (exists_limit A d y).choose_spec)
  map_smul' c x := tendsto_nhds_unique (exists_limit A d (c • x)).choose_spec
    (by simpa only [map_smul, RingHom.id_apply] using
      (exists_limit A d x).choose_spec.const_smul c)
  norm_map' x := tendsto_nhds_unique (exists_limit A d x).choose_spec.norm
    (by simp only [compare_norm, tendsto_const_nhds])

theorem converges (x : H) :
    Tendsto (fun t => compare A d t x) atTop (𝓝 (wave A d x)) :=
  (exists_limit A d x).choose_spec

theorem norm_wave (x : H) : ‖wave A d x‖ = ‖x‖ := (wave A d).norm_map x

theorem asymptote_iff (x y : H) :
    Tendsto (fun t => ‖Coulomb.propagator A (d.time t) y - reference A d t x‖)
      atTop (𝓝 0) ↔ wave A d x = y := by
  have he (t : ℝ) : ‖Coulomb.propagator A (d.time t) y - reference A d t x‖ =
      dist (compare A d t x) y := by
    change ‖(atom A).U (d.time t) y - reference A d t x‖ = _
    rw [← dist_eq_norm, dist_comm, ← (atom A).dist_map (-(d.time t)), Dynamics.cancel,
      compare_apply]
  simp only [he, ← tendsto_iff_dist_tendsto_zero]
  exact ⟨tendsto_nhds_unique (converges A d x), fun h => h ▸ converges A d x⟩

/-- Norm asymptote for the actual closed Coulomb Hamiltonian. -/
theorem asymptotic (x : H) :
    Tendsto (fun t => ‖Coulomb.propagator A (d.time t) (wave A d x) - reference A d t x‖)
      atTop (𝓝 0) :=
  (asymptote_iff A d x _).mpr rfl

namespace Test

variable (u : Test)

theorem trajectory_limit : Tendsto (u.trajectory A d) atTop (𝓝 (wave A d u.state)) := by
  obtain ⟨y, hy⟩ := u.trajectory_converges A d
  exact tendsto_nhds_unique (u.comparison_converges A d hy) (converges A d u.state) ▸ hy

/-- Explicit strong error on the total family of test vectors. -/
theorem wave_error {t : ℝ} (ht : 0 < t) :
    ‖wave A d u.state - compare A d t u.state‖ ≤
      u.cost A * (tail t + screenLoss t) := by
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (u.trajectory A d t) _).trans
    (add_le_add (u.trajectory_error A d (u.trajectory_limit A d) ht)
      (u.preparation_error A d ht))

end Test
end QM.WaveOperators.Dollard
