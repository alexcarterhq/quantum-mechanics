module

public import QM.Lindblad.Structure
public import QM.Lindblad.Continuity.Exponential
public import QM.Lindblad.Continuity.Pure

/-!
# The finite-dimensional GKSL theorem for continuous channel semigroups

We assume the composition law and continuity at zero on pure inputs.
No generator or differentiability is supplied as data.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

structure IsMarkov (T : ℝ≥0 → CPTPMap d d) : Prop where
  zero : T 0 = CPTPMap.id
  add : ∀ t s, T (t+s) = (T t).compose (T s)
  continuous : ∀ ψ : Ket d,
    Tendsto (fun t => T t (MState.pure ψ)) (𝓝 0) (𝓝 (MState.pure ψ))

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

theorem state_continuous (ρ : MState d) :
    Continuous (fun t => M.channel t ρ) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply state_limit_iff.mpr
  exact ((M.master_equation ρ.m t).continuousAt.tendsto).comp
    (NNReal.continuous_coe.tendsto t)

theorem isMarkov : IsMarkov M.channel where
  zero := M.channel_zero
  add := M.semigroup
  continuous ψ := by
    have ht := (M.state_continuous (MState.pure ψ)).tendsto 0
    rwa [M.channel_zero, CPTPMap.id_MState] at ht

end Model

namespace IsMarkov

variable {T : ℝ≥0 → CPTPMap d d}

/-- A convenient extension by the initial channel on negative arguments.
The proofs use it only at nonnegative times. -/
def family (T : ℝ≥0 → CPTPMap d d) (u : ℝ) : Super d :=
  (T u.toNNReal).map.toContinuousLinearMap

theorem family_zero (h : IsMarkov T) : family T 0 = 1 := by
  rw [family, Real.toNNReal_zero, h.zero, CPTPMap.id_map]
  rfl

theorem family_add (h : IsMarkov T) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    family T (t+s) = family T t * family T s := by
  rw [family, Real.toNNReal_add ht hs, h.add]
  rfl

theorem family_limit (h : IsMarkov T) :
    Tendsto (family T) (𝓝[≥] 0) (𝓝 1) := by
  apply Continuity.pure_limit_iff.mpr
  intro ψ
  have hu : Tendsto Real.toNNReal (𝓝[≥] 0) (𝓝 0) := by
    simpa only [Real.toNNReal_zero] using
      (continuous_real_toNNReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
  exact (state_limit_iff.mp (h.continuous ψ)).comp hu

theorem exponential (h : IsMarkov T) :
    ∃ D : Super d, ∀ t : ℝ, 0 ≤ t → family T t = exp (t • D) :=
  Continuity.exponential (A := Super d) (F := family T) h.family_zero
    h.family_add h.family_limit

theorem lindblad [Nonempty d] (h : IsMarkov T) (hbar : Hbar) :
    ∃ M : Model d (d × d), M.hbar = hbar ∧ Structure.Traceless M ∧ M.channel = T := by
  obtain ⟨D,hD⟩ := h.exponential
  have hp : ∀ t : ℝ, 0 ≤ t → CP (exp (t • D)) ∧ TP (exp (t • D)) := by
    intro t ht
    rw [← hD t ht]
    exact ⟨(T t.toNNReal).cp, (T t.toNNReal).TP⟩
  obtain ⟨M,hh,hM,he⟩ := (gksl hbar D).mp hp
  refine ⟨M, hh, hM, funext fun t => ?_⟩
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  rw [Model.channel_apply, Model.flow, he, ← hD t t.val_nonneg, family, Real.toNNReal_coe]
  rfl

end IsMarkov

theorem semigroup_iff_lindblad [Nonempty d] (hbar : Hbar) (T : ℝ≥0 → CPTPMap d d) :
    IsMarkov T ↔
      ∃ M : Model d (d × d), M.hbar = hbar ∧ Structure.Traceless M ∧ M.channel = T := by
  refine ⟨fun h => h.lindblad hbar, ?_⟩
  rintro ⟨M, -, -, rfl⟩
  exact M.isMarkov

end QM.Lindblad
end
