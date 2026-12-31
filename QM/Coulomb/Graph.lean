module

public import QM.Coulomb.Operator

/-!
# Limits of unbounded operators on a common core

The last result gives convergence of a second operator along a sequence
converging in the graph of the first. This is used in both directions for
the kinetic and Coulomb Hamiltonians.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {A B : X →ₗ.[ℂ] X}

theorem graph_approximation (ha : A.IsClosable) (u : A.closure.domain) :
    ∃ v : ℕ → A.domain, Tendsto (fun n => (v n : X)) atTop (𝓝 (u : X)) ∧
      Tendsto (fun n => A (v n)) atTop (𝓝 (A.closure u)) := by
  have he : ((u : X), A.closure u) ∈ closure (A.graph : Set (X × X)) := by
    rw [← Submodule.topologicalClosure_coe, ha.graph_closure_eq_closure_graph]
    exact A.closure.mem_graph u
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp he
  choose v hv using fun n => A.mem_graph_iff'.mp (hp n)
  have heq : (fun n => ((v n : X), A (v n))) = p := funext hv
  rw [← heq] at ht
  exact ⟨v, ht.fst_nhds, ht.snd_nhds⟩

theorem closed_graph_limit (ha : A.IsClosed) {x y : X} {v : ℕ → A.domain}
    (hx : Tendsto (fun n => (v n : X)) atTop (𝓝 x))
    (hy : Tendsto (fun n => A (v n)) atTop (𝓝 y)) :
    ∃ hx : x ∈ A.domain, A ⟨x,hx⟩ = y := by
  have he : (x,y) ∈ A.graph := IsClosed.mem_of_tendsto ha
    (hx.prodMk_nhds hy) (.of_forall fun n => A.mem_graph (v n))
  obtain ⟨u,hu,heq⟩ := A.mem_graph_iff.mp he
  change (u : X) = x at hu
  subst x
  exact ⟨u.2, heq⟩

theorem graph_closure_limit (ha : A.IsClosable) {x y : X} {v : ℕ → A.domain}
    (hx : Tendsto (fun n => (v n : X)) atTop (𝓝 x))
    (hy : Tendsto (fun n => A (v n)) atTop (𝓝 y)) :
    ∃ hx : x ∈ A.closure.domain, A.closure ⟨x,hx⟩ = y := by
  refine closed_graph_limit ha.closure_isClosed
    (v := fun n => Submodule.inclusion A.le_closure.1 (v n)) hx ?_
  exact hy.congr fun n => LinearPMap.apply_comp_inclusion A.le_closure (v n)

theorem relative_limit [CompleteSpace X] (hb : B.IsClosed) (hd : A.domain ≤ B.domain)
    {a b : ℝ}
    (hbound : ∀ v : A.domain, ‖B (Submodule.inclusion hd v)‖ ≤
      a * ‖A v‖ + b * ‖(v : X)‖)
    {x y : X} {v : ℕ → A.domain}
    (hx : Tendsto (fun n => (v n : X)) atTop (𝓝 x))
    (hy : Tendsto (fun n => A (v n)) atTop (𝓝 y)) :
    ∃ hx : x ∈ B.domain, Tendsto (fun n => B (Submodule.inclusion hd (v n))) atTop
      (𝓝 (B ⟨x,hx⟩)) := by
  have hc : CauchySeq (fun n => B (Submodule.inclusion hd (v n))) := by
    have hu := cauchySeq_iff_tendsto_dist_atTop_0.mp hx.cauchySeq
    have hw := cauchySeq_iff_tendsto_dist_atTop_0.mp hy.cauchySeq
    have he := (hw.const_mul a).add (hu.const_mul b)
    simp only [mul_zero, add_zero] at he
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => dist_nonneg) fun ij => ?_
    have hm := hbound (v ij.1 - v ij.2)
    rw [map_sub, LinearPMap.map_sub, LinearPMap.map_sub] at hm
    simp only [dist_eq_norm]
    exact hm
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨hu,he⟩ := closed_graph_limit hb (v := fun n => Submodule.inclusion hd (v n)) hx hz
  exact ⟨hu, he.symm ▸ hz⟩

end QM.Coulomb
