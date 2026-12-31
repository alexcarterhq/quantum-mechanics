module

public import QM.Spectral.RAGECriterion
public import QM.Spectral.Expansion

/-!
# Pure point and continuous subspaces without separability
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

def continuousSpace : Submodule ℂ H := ⨅ E : ℝ, (event T sa {E}).ker
def pointSpace : Submodule ℂ H := (continuousSpace T sa)ᗮ

theorem mem_continuousSpace {x : H} : x ∈ continuousSpace T sa ↔ ContinuousState T sa x :=
  Submodule.mem_iInf _

theorem continuousSpace_closed : IsClosed (continuousSpace T sa : Set H) := by
  change IsClosed (↑(⨅ E : ℝ, (event T sa {E}).ker) : Set H)
  rw [Submodule.coe_iInf]
  exact isClosed_iInter (fun E => (event T sa {E}).isClosed_ker)

theorem pointSpace_closed : IsClosed (pointSpace T sa : Set H) :=
  (continuousSpace T sa).isClosed_orthogonal

theorem pointSpace_orthogonal : (pointSpace T sa)ᗮ = continuousSpace T sa := by
  unfold pointSpace
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  exact le_antisymm (Submodule.topologicalClosure_minimal _ le_rfl
    (continuousSpace_closed T sa)) (Submodule.le_topologicalClosure _)

instance pointSpace_projection : (pointSpace T sa).HasOrthogonalProjection := by
  have : CompleteSpace (pointSpace T sa) := (pointSpace_closed T sa).completeSpace_coe
  infer_instance

/-- The pure point projection is defined even if different states have no
common countable carrier for their atoms. -/
def pointPart : H →L[ℂ] H := (pointSpace T sa).starProjection

theorem pointPart_mem (x : H) : pointPart T sa x ∈ pointSpace T sa :=
  (pointSpace T sa).starProjection_apply_mem x

theorem pointPart_eq_self {x : H} : pointPart T sa x = x ↔ x ∈ pointSpace T sa :=
  Submodule.starProjection_eq_self_iff

theorem continuous_residual (x : H) : ContinuousState T sa (x - pointPart T sa x) := by
  rw [← mem_continuousSpace,← pointSpace_orthogonal]
  exact Submodule.sub_starProjection_mem_orthogonal x

theorem event_pointPart (E : ℝ) (x : H) :
    event T sa {E} (pointPart T sa x) = event T sa {E} x := by
  have he := continuous_residual T sa x E
  rw [map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem sharp_mem_pointSpace (E : ℝ) (x : H) :
    event T sa {E} x ∈ pointSpace T sa := by
  rw [pointSpace,Submodule.mem_orthogonal]
  intro y hy
  have hp := (event_projection T sa {E}).isSelfAdjoint.star_eq
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hp,
    (mem_continuousSpace T sa).mp hy E,inner_zero_left]

theorem sharp_phase (h : Hbar) (E t : ℝ) (x : H) :
    evolve T sa h t (event T sa {E} x) = phase h E t • event T sa {E} x := by
  obtain ⟨hx,he⟩ := singleton_eigen T sa x E
  exact evolve_eigenvector T sa h ⟨_,hx⟩ E he t

end QM.Spectral
