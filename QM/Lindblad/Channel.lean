module

public import QM.Lindblad.Evolution
public import QM.Composite

/-! # The physical channel semigroup and stationary states -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

open scoped NNReal

def channel (t : ℝ≥0) : CPTPMap d d where
  toLinearMap := (M.flow t).toLinearMap
  cp := M.flow_cp t.val_nonneg
  TP := M.flow_tp t

theorem channel_apply (t : ℝ≥0) (X : Mat d) : (M.channel t).map X = M.flow t X := rfl

theorem channel_state (t : ℝ≥0) (ρ : MState d) : (M.channel t ρ).m = M.flow t ρ.m := rfl

theorem channel_zero : M.channel 0 = CPTPMap.id := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  rw [channel_apply, NNReal.coe_zero, M.flow_zero, one_apply_eq_self, CPTPMap.id_map]
  rfl

theorem semigroup (t s : ℝ≥0) :
    M.channel (t+s) = (M.channel t).compose (M.channel s) := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  change (M.channel (t+s)).map X = (M.channel t).map ((M.channel s).map X)
  rw [channel_apply, channel_apply, channel_apply, NNReal.coe_add, flow_add, mul_apply_eq_comp]

theorem state_add (t s : ℝ≥0) (ρ : MState d) :
    M.channel (t+s) ρ = M.channel t (M.channel s ρ) := by
  apply MState.ext_m
  rw [channel_state, channel_state, channel_state, NNReal.coe_add, flow_add, mul_apply_eq_comp]

theorem flow_fixed_iff (X : Mat d) :
    (∀ t : ℝ, M.flow t X = X) ↔ M.generator X = 0 := by
  constructor
  · intro h
    have hd := M.master_equation X 0
    rw [show (fun t => M.flow t X) = fun _ : ℝ => X from funext h] at hd
    exact hd.unique (hasDerivAt_const _ _)
  intro hg t
  have hs : M.IsSolution (fun _ => X) := by
    intro u
    rw [hg]
    exact hasDerivAt_const u X
  exact M.flow_eq hs rfl t

theorem forward_fixed_iff (X : Mat d) :
    (∀ t : ℝ≥0, M.flow t X = X) ↔ M.generator X = 0 := by
  rw [← flow_fixed_iff]
  refine ⟨fun h t => ?_, fun h t => h t⟩
  rcases le_total 0 t with ht|ht
  · exact h ⟨t,ht⟩
  have hx : M.flow (-t) X = X := h ⟨-t, neg_nonneg.mpr ht⟩
  have he := congrArg (fun A : Super d => A X) (M.flow_add t (-t))
  change M.flow (t + -t) X = (M.flow t * M.flow (-t)) X at he
  rw [add_neg_cancel, flow_zero, one_apply_eq_self, mul_apply_eq_comp, hx] at he
  exact he.symm

def Stationary (ρ : MState d) : Prop := ∀ t : ℝ≥0, M.channel t ρ = ρ

theorem stationary_iff (ρ : MState d) : M.Stationary ρ ↔ M.generator ρ.m = 0 := by
  rw [← forward_fixed_iff]
  constructor
  · intro h t
    rw [← channel_state, h t]
  intro h t
  exact MState.ext_m (h t)

theorem remote_marginal {e : Type*} [Fintype e] [DecidableEq e] (t : ℝ≥0)
    (ρ : MState (d × e)) :
    (((M.channel t).prod (CPTPMap.id (dIn := e))) ρ).traceLeft = ρ.traceLeft :=
  Composite.no_signal_to_right _ _

end Model

end QM.Lindblad
end
