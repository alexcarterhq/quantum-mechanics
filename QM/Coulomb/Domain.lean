module

public import QM.Coulomb.Graph
public import QM.Coulomb.Hydrogen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The domain of the physical Coulomb Hamiltonian

The singular Coulomb term is relatively bounded with arbitrarily small
relative bound. Hence convergence in the graph of the sum implies separate
convergence of the two terms. Conversely, approximation in the free kinetic
graph suffices to approximate the full Hamiltonian.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space Filter
open scoped Topology

variable (H : HydrogenAtom 3)

theorem potential_closed : H.potentialOperator.IsClosed :=
  (SpaceDQuantumSystem.potentialOperator_isSelfAdjoint H.potential_AESM).isClosed

theorem core_le_potential : H.hamiltonianOperator.domain ≤ H.potentialOperator.domain :=
  inf_le_right

private def boundConst : ℝ :=
  2 * (H.k ^ 2 + 1) / ((1/2) * coefficient H.toSpaceDQuantumSystem)

private theorem potential_graph_bound (u : H.hamiltonianOperator.domain) :
    ‖H.potentialOperator (Submodule.inclusion (core_le_potential H) u)‖ ≤
      1 * ‖H.hamiltonianOperator u‖ + (2 * boundConst H) * ‖(u : SpaceDHilbertSpace 3)‖ := by
  let x := (u : SpaceDHilbertSpace 3)
  have hk : x ∈ H.kineticOperator.domain := u.property.1
  have hv := kinetic_le_potential H hk
  have hb : ‖H.potentialOperator ⟨x,hv⟩‖ ≤
      1/2 * ‖H.kineticOperator ⟨x,hk⟩‖ + boundConst H * ‖x‖ :=
    potential_relative_bound H (1/2) (by norm_num) x hk
  have ht : ‖H.kineticOperator ⟨x,hk⟩‖ ≤
      ‖H.hamiltonianOperator u‖ + ‖H.potentialOperator ⟨x,hv⟩‖ := by
    have he : H.kineticOperator ⟨x,hk⟩ =
        H.hamiltonianOperator u - H.potentialOperator ⟨x,hv⟩ :=
      (add_sub_cancel_right _ _).symm
    rw [he]
    exact norm_sub_le _ _
  change ‖H.potentialOperator ⟨x,hv⟩‖ ≤ _ + _ * ‖x‖
  linarith

/-- Simultaneous convergence of the state, its total energy vector and its
potential energy vector. No smoothness of the limit is assumed. -/
theorem core_sequence (u : (hamiltonian H).domain) :
    ∃ (v : ℕ → H.hamiltonianOperator.domain)
      (hv : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain),
      Tendsto (fun n => (v n : SpaceDHilbertSpace 3)) atTop (𝓝 (u : SpaceDHilbertSpace 3)) ∧
      Tendsto (fun n => H.hamiltonianOperator (v n)) atTop (𝓝 (hamiltonian H u)) ∧
      Tendsto (fun n => H.potentialOperator (Submodule.inclusion (core_le_potential H) (v n)))
        atTop (𝓝 (H.potentialOperator ⟨_, hv⟩)) := by
  obtain ⟨v, hx, hy⟩ := graph_approximation (essentially_self_adjoint H).isClosable u
  obtain ⟨hv, h⟩ := relative_limit (potential_closed H) (core_le_potential H)
    (potential_graph_bound H) hx hy
  exact ⟨v, hv, hx, hy, h⟩

theorem separate_terms (u : (hamiltonian H).domain) :
    ∃ (hk : (u : SpaceDHilbertSpace 3) ∈ H.kineticOperator.closure.domain)
      (hv : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain),
      hamiltonian H u =
        H.kineticOperator.closure ⟨_,hk⟩ + H.potentialOperator ⟨_,hv⟩ := by
  obtain ⟨v,hv,hx,hy,hz⟩ := core_sequence H u
  let w : ℕ → H.kineticOperator.domain := fun n => ⟨(v n).val, (v n).property.1⟩
  have ht : Tendsto (fun n => H.kineticOperator (w n)) atTop
      (𝓝 (hamiltonian H u - H.potentialOperator ⟨_,hv⟩)) := by
    refine (hy.sub hz).congr fun n => ?_
    exact add_sub_cancel_right _ _
  obtain ⟨hk,he⟩ := graph_closure_limit (kinetic_essential H.toSpaceDQuantumSystem).isClosable
    (v := w) hx ht
  exact ⟨hk, hv, (sub_eq_iff_eq_add.mp he.symm)⟩

/-- The Coulomb singularity imposes no further domain condition in three dimensions. -/
theorem domain_eq_kinetic : (hamiltonian H).domain = H.kineticOperator.closure.domain := by
  apply le_antisymm
  · intro x hx
    exact (separate_terms H ⟨x,hx⟩).choose
  intro x hx
  obtain ⟨v, hu, ht⟩ := graph_approximation (kinetic_essential H.toSpaceDQuantumSystem).isClosable
    ⟨x,hx⟩
  have hb (w : H.kineticOperator.domain) :
      ‖H.potentialOperator (Submodule.inclusion (kinetic_le_potential H) w)‖ ≤
      (1/2) * ‖H.kineticOperator w‖ + boundConst H * ‖(w : SpaceDHilbertSpace 3)‖ :=
    potential_relative_bound H _ (by norm_num : (0:ℝ) < 1/2) _ w.property
  obtain ⟨hv, hz⟩ := relative_limit (potential_closed H) (kinetic_le_potential H) hb hu ht
  let w : ℕ → H.hamiltonianOperator.domain :=
    fun n => ⟨(v n).val, (v n).property, kinetic_le_potential H (v n).property⟩
  exact (graph_closure_limit (essentially_self_adjoint H).isClosable
    (v := w) hu (ht.add hz)).choose

theorem hamiltonian_eq_sum :
    hamiltonian H = H.kineticOperator.closure + H.potentialOperator := by
  have hv : (hamiltonian H).domain ≤ H.potentialOperator.domain := by
    intro x hx
    obtain ⟨_, h, _⟩ := separate_terms H ⟨x,hx⟩
    exact h
  have hd : (hamiltonian H).domain = (H.kineticOperator.closure + H.potentialOperator).domain := by
    rw [LinearPMap.add_domain, ← domain_eq_kinetic H, inf_eq_left.mpr hv]
  apply LinearPMap.dExt hd
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  change x = y at h
  subst y
  obtain ⟨hk,hv',he⟩ := separate_terms H ⟨x,hx⟩
  exact he

end QM.Coulomb
