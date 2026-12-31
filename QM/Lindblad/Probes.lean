module

public import QM.Lindblad.Return

/-!
# A finite list of survival tests

One can choose d² pure input projectors, independently of the dynamics,
that form a complex basis of the full matrix space. Only the return
probability in each of these tests needs a continuity hypothesis.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

structure Probes (d : Type*) [Fintype d] [DecidableEq d] where
  ket : Fin (Fintype.card d ^ 2) → Ket d
  independent : LinearIndependent ℂ (fun i => (MState.pure (ket i)).m)
  spans : Submodule.span ℂ (Set.range fun i => (MState.pure (ket i)).m) = ⊤

theorem probes_exist (d : Type*) [Fintype d] [DecidableEq d] : Nonempty (Probes d) := by
  let S := Set.range fun ψ : Ket d => (MState.pure ψ).m
  have hs : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro X _
    exact Continuity.density_span (Submodule.span ℂ S) (fun ψ =>
      Submodule.subset_span (show (MState.pure ψ).m ∈ S from ⟨ψ,rfl⟩)) X
  have he := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [hs] at he
  have hn : Module.finrank ℂ (⊤ : Submodule ℂ (Matrix d d ℂ)) = Fintype.card d ^ 2 := by
    simp [Module.finrank_matrix, sq]
  rw [hn] at he
  obtain ⟨f,hf,hsf,hif⟩ := he
  change ∀ i, ∃ ψ : Ket d, (MState.pure ψ).m = f i at hf
  choose ψ hψ using hf
  have h : (fun i => (MState.pure (ψ i)).m) = f := funext hψ
  exact ⟨⟨ψ, h.symm ▸ hif, h.symm ▸ hsf⟩⟩

namespace Probes

variable (P : Probes d)

def eval : Super d →ₗ[ℂ] (Fin (Fintype.card d ^ 2) → Mat d) where
  toFun T i := T (MState.pure (P.ket i)).m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embedding : Topology.IsEmbedding P.eval := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply LinearMap.isClosedEmbedding_of_injective
  rw [LinearMap.ker_eq_bot']
  intro T h
  have hk : ⊤ ≤ T.toLinearMap.ker := by
    rw [← P.spans, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact congrFun h i
  exact ContinuousLinearMap.ext fun X => hk (show X ∈ (⊤ : Submodule ℂ (Mat d)) from trivial)

theorem limit_iff {α : Type*} {l : Filter α} {F : α → Super d} {T : Super d} :
    Tendsto F l (𝓝 T) ↔ ∀ i,
      Tendsto (fun a => F a (MState.pure (P.ket i)).m) l (𝓝 (T (MState.pure (P.ket i)).m)) := by
  rw [P.embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

def pass (T : ℝ≥0 → CPTPMap d d) : Prop := ∀ i,
  Tendsto (fun t => ((returnTest (P.ket i)).measure (T t (MState.pure (P.ket i))) true : ℝ))
    (𝓝[>] 0) (𝓝 1)

theorem pass_iff (T : ℝ≥0 → CPTPMap d d) : P.pass T ↔ Returns T := by
  refine ⟨fun h ψ => ?_, fun h i => h (P.ket i)⟩
  let F : ℝ≥0 → Super d := fun t => (T t).map.toContinuousLinearMap
  have ht : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    refine P.limit_iff.mpr fun i => ?_
    exact state_limit_iff.mp
      ((return_iff _ (fun t => T t (MState.pure (P.ket i)))).mp (h i))
  exact (return_iff _ (fun t => T t (MState.pure ψ))).mpr
    (state_limit_iff.mpr (Continuity.pure_limit_iff.mp ht ψ))

theorem gksl [Nonempty d] (hbar : Hbar) (T : ℝ≥0 → CPTPMap d d)
    (hadd : ∀ s t, T (s+t) = (T s).compose (T t)) :
    P.pass T ↔
      ∃ M : Model d (d × d), M.hbar = hbar ∧ Structure.Traceless M ∧ M.channel = T := by
  rw [P.pass_iff, returns_iff_lindblad hbar _ hadd]

end Probes

end QM.Lindblad
end
