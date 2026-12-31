module

public import QM.Lindblad.Modes

/-!
# Pointwise tests on pure states suffice for convergence in norm

Every matrix lies in the complex span of pure state densities.
Evaluation on all these densities is therefore an injective linear
map into a product, hence a topological embedding in finite dimension.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Continuity

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem density_span (V : Submodule ℂ (Mat d)) (h : ∀ ψ : Ket d, (MState.pure ψ).m ∈ V)
    (X : Mat d) : X ∈ V := by
  have hs (ρ : MState d) : ρ.m ∈ V := by
    obtain ⟨ψ,hψ⟩ := ρ.spectralDecomposition
    rw [MState.m, hψ, HermitianMat.mat_finset_sum]
    apply V.sum_mem
    intro i _
    rw [HermitianMat.mat_smul, ← Complex.coe_smul]
    exact V.smul_mem _ (h (ψ i))
  have hp (Y : HermitianMat d ℂ) (hy : 0 ≤ Y) : Y.mat ∈ V := by
    rcases hy.eq_or_lt with rfl|hY
    · rw [HermitianMat.mat_zero]
      exact V.zero_mem
    have ht : 0 < Y.trace := Y.trace_pos hY
    let ρ : MState d := ⟨Y.trace⁻¹ • Y, smul_nonneg (inv_nonneg.mpr ht.le) hy,
      by simp [ht.ne']⟩
    have hρ : Y.trace • ρ.m = Y.mat := by
      change Y.trace • (Y.trace⁻¹ • Y).mat = _
      rw [HermitianMat.mat_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [← hρ, ← Complex.coe_smul]
    exact V.smul_mem _ (hs ρ)
  have hh (Y : HermitianMat d ℂ) : Y.mat ∈ V := by
    rw [← Y.posPart_add_negPart, HermitianMat.mat_sub]
    exact V.sub_mem (hp _ Y.posPart_nonneg) (hp _ Y.negPart_nonneg)
  rw [← realPart_add_I_smul_imaginaryPart X]
  exact V.add_mem (hh _) (V.smul_mem _ (hh _))

def evaluatePure : Super d →ₗ[ℂ] (Ket d → Mat d) where
  toFun T ψ := T (MState.pure ψ).m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_embedding : Topology.IsEmbedding (evaluatePure (d := d)) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply LinearMap.isClosedEmbedding_of_injective
  rw [LinearMap.ker_eq_bot']
  intro T h
  have hker (ψ : Ket d) : (MState.pure ψ).m ∈ T.toLinearMap.ker := congrFun h ψ
  exact ContinuousLinearMap.ext fun X => density_span _ hker X

theorem pure_limit_iff {α : Type*} {l : Filter α} {F : α → Super d} {T : Super d} :
    Tendsto F l (𝓝 T) ↔ ∀ ψ : Ket d,
      Tendsto (fun a => F a (MState.pure ψ).m) l (𝓝 (T (MState.pure ψ).m)) := by
  rw [evaluation_embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

end Continuity

end QM.Lindblad
end
