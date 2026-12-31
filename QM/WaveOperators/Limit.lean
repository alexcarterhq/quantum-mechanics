module

public import QM.Stone
import Mathlib.Tactic.Linarith

/-!
# Strong wave operators

For two strongly continuous unitary groups on one Hilbert space,
the comparison family is `U(-t) U₀(t)`. Norm convergence on a total
family determines a unique linear isometry on the entire Hilbert space.
No operator-norm convergence or surjectivity is assumed.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology ComplexInnerProductSpace

namespace QM.WaveOperators

/-- The positive parameter tends to infinity in either direction. -/
inductive Direction
  | incoming
  | outgoing

namespace Direction

/-- Physical time in each of the two limits. -/
def time : Direction → ℝ → ℝ
  | incoming => fun t => -t
  | outgoing => fun t => t

variable (d : Direction)

@[simp] theorem time_time (t : ℝ) : d.time (d.time t) = t := by
  cases d <;> simp [time]

theorem time_add (s t : ℝ) : d.time (s + t) = d.time s + d.time t := by
  cases d <;> simp [time, add_comm]

@[simp] theorem abs_time (t : ℝ) : |d.time t| = |t| := by
  cases d <;> simp [time]

theorem continuous : Continuous d.time := by
  cases d
  · exact continuous_neg
  · exact continuous_id

theorem derivative (t : ℝ) : HasDerivAt d.time (d.time 1) t := by
  cases d
  · exact (hasDerivAt_id' t).neg
  · exact hasDerivAt_id' t

end Direction

/-- A unitary time evolution with strong continuity. -/
structure Dynamics (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  U : ℝ → H →L[ℂ] H
  group : Spectral.IsPropagator U

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Dynamics

/-- The exact spectral dynamics of a self-adjoint Hamiltonian. -/
def ofHamiltonian (h : Hbar) (A : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint A) : Dynamics H :=
  ⟨Spectral.evolve A sa h, Spectral.propagator h A sa⟩

variable (V : Dynamics H)

@[simp] theorem zero (x : H) : V.U 0 x = x := by
  rw [V.group.zero]
  rfl

theorem compose (s t : ℝ) (x : H) : V.U s (V.U t x) = V.U (s + t) x := by
  rw [V.group.add]
  rfl

@[simp] theorem cancel (s : ℝ) (x : H) : V.U (-s) (V.U s x) = x := by
  rw [V.compose, neg_add_cancel, V.zero]

@[simp] theorem cancel' (s : ℝ) (x : H) : V.U s (V.U (-s) x) = x := by
  rw [V.compose, add_neg_cancel, V.zero]

@[simp] theorem norm (t : ℝ) (x : H) : ‖V.U t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (V.group.unitary t) _

@[simp] theorem dist_map (t : ℝ) (x y : H) : dist (V.U t x) (V.U t y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, V.norm, dist_eq_norm]

@[simp] theorem inner (t : ℝ) (x y : H) : ⟪V.U t x, V.U t y⟫ = ⟪x, y⟫ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary (V.group.unitary t) _ _

theorem action_tendsto {ι : Type*} {l : Filter ι} {s : ι → ℝ} {f : ι → H}
    {t : ℝ} {x : H} (hs : Tendsto s l (𝓝 t)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => V.U (s i) (f i)) l (𝓝 (V.U t x)) := by
  have hc : Tendsto (fun i => V.U (s i) x) l (𝓝 (V.U t x)) :=
    ((V.group.continuous x).tendsto t).comp hs
  apply hc.congr_dist
  simpa only [V.dist_map, dist_comm x] using (tendsto_iff_dist_tendsto_zero.mp hf)

theorem action_continuous {X : Type*} [TopologicalSpace X] {s : X → ℝ} {f : X → H}
    (hs : Continuous s) (hf : Continuous f) : Continuous fun i => V.U (s i) (f i) :=
  continuous_iff_continuousAt.mpr fun i => V.action_tendsto (hs.tendsto i) (hf.tendsto i)

end Dynamics

variable (V V₀ : Dynamics H) (d : Direction)

/-- Finite-time comparison of the interacting and reference evolutions. -/
def comparison (s : ℝ) : H →L[ℂ] H := V.U (-s) * V₀.U s

theorem comparison_apply (s : ℝ) (x : H) :
    comparison V V₀ s x = V.U (-s) (V₀.U s x) := rfl

@[simp] theorem norm_comparison (s : ℝ) (x : H) : ‖comparison V V₀ s x‖ = ‖x‖ := by
  simp only [comparison_apply, Dynamics.norm]

@[simp] theorem dist_comparison (s : ℝ) (x y : H) :
    dist (comparison V V₀ s x) (comparison V V₀ s y) = dist x y := by
  simp only [comparison_apply, Dynamics.dist_map]

/-- The space on which a strong limit exists in the given time direction. -/
def convergentStates : Submodule ℂ H where
  carrier := {x | ∃ y, Tendsto (fun t => comparison V V₀ (d.time t) x) atTop (𝓝 y)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by simpa only [map_add] using hu.add hv⟩
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    exact ⟨c • u, by simpa only [map_smul] using hu.const_smul c⟩

theorem mem_convergentStates (x : H) :
    x ∈ convergentStates V V₀ d ↔
      ∃ y, Tendsto (fun t => comparison V V₀ (d.time t) x) atTop (𝓝 y) :=
  Iff.rfl

/-- Uniform isometry makes the convergence space closed in norm. -/
theorem convergentStates_closed : IsClosed (convergentStates V V₀ d : Set H) := by
  apply isClosed_of_closure_subset
  intro x hx
  rw [SetLike.mem_coe, mem_convergentStates]
  change ∃ y, map (fun t => comparison V V₀ (d.time t) x) atTop ≤ 𝓝 y
  rw [← cauchy_iff_exists_le_nhds, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  obtain ⟨v, hv⟩ := (mem_convergentStates V V₀ d u).mp hu
  refine ⟨Metric.ball v (ε / 2), ?_, ?_⟩
  · rw [Filter.mem_map]
    filter_upwards [Metric.tendsto_nhds.mp hv (ε / 4) (by positivity)] with t ht
    change dist (comparison V V₀ (d.time t) x) v < ε / 2
    refine lt_of_le_of_lt (dist_triangle _ (comparison V V₀ (d.time t) u) _) ?_
    rw [dist_comparison]
    linarith
  · intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    exact lt_of_le_of_lt (dist_triangle_right _ _ v) (by linarith)

/-- A wave operator is a strong limit. The isometry assertion will follow
from the convergence hypotheses in `exists_of_dense_span`. -/
structure WaveOperator where
  W : H →ₗᵢ[ℂ] H
  converges : ∀ x, Tendsto (fun t => comparison V V₀ (d.time t) x) atTop (𝓝 (W x))

namespace WaveOperator

variable {V V₀ d}

instance : Subsingleton (WaveOperator V V₀ d) where
  allEq := by
    rintro ⟨W, hW⟩ ⟨W', hW'⟩
    have h : W = W' := by
      ext x
      exact tendsto_nhds_unique (hW x) (hW' x)
    cases h
    rfl

theorem exists_iff :
    Nonempty (WaveOperator V V₀ d) ↔ convergentStates V V₀ d = ⊤ := by
  constructor
  · rintro ⟨Ω⟩
    exact eq_top_iff.mpr fun x _ => ⟨Ω.W x, Ω.converges x⟩
  intro h
  have hall (x : H) : ∃ y, Tendsto (fun t => comparison V V₀ (d.time t) x) atTop (𝓝 y) :=
    (mem_convergentStates V V₀ d x).mp (by rw [h]; trivial)
  choose w hw using hall
  let W : H →ₗ[ℂ] H :=
    { toFun := w
      map_add' := fun x y => tendsto_nhds_unique (hw (x + y))
        (by simpa only [map_add] using (hw x).add (hw y))
      map_smul' := fun c x => tendsto_nhds_unique (hw (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hw x).const_smul c) }
  have hn (x : H) : ‖W x‖ = ‖x‖ :=
    tendsto_nhds_unique (hw x).norm (by simp)
  exact ⟨⟨⟨W, hn⟩, hw⟩⟩

/-- It suffices to check strong convergence on a total family, even when
the family is not a vector space. -/
theorem exists_of_dense_span (S : Set H) (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hs : ∀ x ∈ S, ∃ y, Tendsto (fun t => comparison V V₀ (d.time t) x) atTop (𝓝 y)) :
    Nonempty (WaveOperator V V₀ d) := by
  rw [exists_iff, ← top_le_iff, ← hdense]
  apply Submodule.topologicalClosure_minimal _ _ (convergentStates_closed V V₀ d)
  exact Submodule.span_le.mpr fun x hx => hs x hx

end WaveOperator

end QM.WaveOperators
