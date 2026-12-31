module

public import QM.BoseHubbard.AtomicGround

/-!
# Exact degeneracy at every atomic filling boundary

At μ = u n, each site independently has occupation n or n+1. The
ground eigenspace is the full complex span of these configurations,
including entangled vectors. Its dimension is two to the site count.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Atomic

variable {ι : Type*} [Fintype ι] {u μ : ℝ} {n : ℕ}

theorem interior_eigenspace (hu : 0 ≤ u) (hi : Interior u μ n) :
    eigenspace ι u μ (base ι u μ n) = Submodule.span ℂ {ket (filled ι n)} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [(simple_iff hu hi).mp hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact ket_eigen.mpr rfl

theorem interior_rank (ι : Type*) [Fintype ι] (hu : 0 ≤ u) (hi : Interior u μ n) :
    Module.finrank ℂ (eigenspace ι u μ (base ι u μ n)) = 1 := by
  rw [interior_eigenspace hu hi]
  exact finrank_span_singleton (ket_orthonormal.ne_zero _)

def layer (n : ℕ) (σ : ι → Bool) : Occupation ι := fun i => if σ i then n+1 else n

omit [Fintype ι] in
theorem layer_injective (n : ℕ) : Function.Injective (layer (ι := ι) n) := by
  intro σ τ he
  funext i
  have h := congrFun he i
  cases hσ : σ i <;> cases hτ : τ i <;> simp [layer, hσ, hτ] at h ⊢

omit [Fintype ι] in
theorem layer_iff (n : ℕ) (m : Occupation ι) :
    (∃ σ : ι → Bool, layer n σ = m) ↔ ∀ i, m i = n ∨ m i = n + 1 := by
  constructor
  · rintro ⟨σ, rfl⟩ i
    cases hσ : σ i <;> simp [layer, hσ]
  intro hm
  refine ⟨fun i => decide (m i = n+1), ?_⟩
  funext i
  rcases hm i with h | h <;> simp [layer, h]

theorem boundary_support (hu : 0 < u) (n : ℕ) {x : Space ι} :
    x ∈ eigenspace ι u (u * n) (base ι u (u * n) n) ↔
      ∀ m, x m ≠ 0 → ∀ i, m i = n ∨ m i = n + 1 := by
  simp only [eigenspace_iff, level_boundary hu]

theorem layer_orthonormal (n : ℕ) :
    Orthonormal ℂ (ket ∘ (layer (ι := ι) n)) :=
  ket_orthonormal.comp _ (layer_injective n)

theorem boundary_eigenspace (hu : 0 < u) (n : ℕ) :
    eigenspace ι u (u * n) (base ι u (u * n) n) =
      Submodule.span ℂ (Set.range (ket ∘ (layer (ι := ι) n))) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun σ => x (layer n σ), ?_⟩
    apply lp.ext
    funext m
    simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      smul_eq_mul, ket_apply]
    by_cases hm : ∃ σ, layer n σ = m
    · obtain ⟨σ, rfl⟩ := hm
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ ht
        rw [ite_eq_right (fun he => ht (layer_injective n he)), mul_zero]
      · simp
    have hz : x m = 0 := by_contra fun h => hm ((layer_iff n m).mpr
      ((boundary_support hu n).mp hx m h))
    rw [hz]
    exact Finset.sum_eq_zero fun σ _ => by rw [ite_eq_right (fun he => hm ⟨σ, he⟩), mul_zero]
  rintro _ ⟨σ, rfl⟩
  exact ket_eigen.mpr ((level_boundary hu n _).mpr ((layer_iff n _).mp ⟨σ, rfl⟩))

theorem boundary_finite (ι : Type*) [Fintype ι] (hu : 0 < u) (n : ℕ) :
    FiniteDimensional ℂ (eigenspace ι u (u * n) (base ι u (u * n) n)) := by
  classical
  rw [boundary_eigenspace hu]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem boundary_rank (ι : Type*) [Fintype ι] (hu : 0 < u) (n : ℕ) :
    Module.finrank ℂ (eigenspace ι u (u * n) (base ι u (u * n) n)) =
      2 ^ Fintype.card ι := by
  classical
  rw [boundary_eigenspace hu, finrank_span_eq_card (layer_orthonormal n).linearIndependent,
    Fintype.card_fun, Fintype.card_bool]

end Atomic

end QM.BoseHubbard
end
