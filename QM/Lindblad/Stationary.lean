module

public import QM.Lindblad.Channel
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Every finite-dimensional Lindblad semigroup has an invariant state

If the image of the state space under the generator missed zero,
a separating functional would increase strictly along every trajectory.
This contradicts maximality of the functional at a compact maximizer.
No detailed balance or irreducibility is required.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

private theorem zero_in_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (D : E →L[ℝ] E)
    (hflow : ∀ x ∈ K, ∃ f : ℝ → E, f 0 = x ∧ HasDerivAt f (D x) 0 ∧
      ∀ t, 0 ≤ t → f t ∈ K) :
    0 ∈ D '' K := by
  by_contra hh
  have hv : Convex ℝ (D '' K) := hc.linear_image D.toLinearMap
  obtain ⟨L,u,hL,hu⟩ := geometric_hahn_banach_point_closed hv (hk.image D.continuous).isClosed hh
  rw [map_zero] at hL
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hn L.continuous.continuousOn
  obtain ⟨f,hf,hd,hs⟩ := hflow x hx
  have ht := (L.hasFDerivAt.comp_hasDerivAt 0 hd).tendsto_slope_zero_right
  have hle : L (D x) ≤ 0 := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [Function.comp_apply, zero_add, hf, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le)
      (sub_nonpos.mpr (hm (hs t ht'.le)))
  exact (hL.trans (hu (D x) ⟨x,hx,rfl⟩)).not_ge hle

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem states_compact : IsCompact (Set.range (MState.m (d := d))) :=
  isCompact_range (HermitianMat.continuous_mat.comp MState.toMat_IsEmbedding.continuous)

theorem states_convex : Convex ℝ (Set.range (MState.m (d := d))) := by
  let f : HermitianMat d ℂ →L[ℝ] Mat d := HermitianMat.matₗ
  change Convex ℝ (Set.range (f ∘ MState.M))
  rw [Set.range_comp]
  exact (MState.convex d).linear_image f.toLinearMap

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

theorem exists_stationary [Nonempty d] : ∃ ρ : MState d, M.Stationary ρ := by
  have hn : (Set.range (MState.m (d := d))).Nonempty := Set.range_nonempty _
  have hz : (0 : Mat d) ∈ M.generator.restrictScalars ℝ '' Set.range MState.m := by
    refine zero_in_image states_compact states_convex hn _ ?_
    rintro _ ⟨ρ,rfl⟩
    refine ⟨fun t => M.flow t ρ.m, ?_, ?_, ?_⟩
    · simp [M.flow_zero]
    · have hd := M.master_equation ρ.m 0
      simp only [M.flow_zero, one_apply_eq_self] at hd
      exact hd
    intro t ht
    exact ⟨M.channel ⟨t,ht⟩ ρ, rfl⟩
  obtain ⟨_,⟨ρ,rfl⟩,he⟩ := hz
  exact ⟨ρ,(M.stationary_iff ρ).mpr he⟩

end Model

end QM.Lindblad
end
