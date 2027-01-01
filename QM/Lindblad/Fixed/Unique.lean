module

public import QM.Lindblad.Fixed.Invariant
import Mathlib.Tactic.Module

/-! # Uniqueness criterion with a faithful invariant state -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

omit [Fintype d] [DecidableEq d] in
private theorem polarize_mem {V : Submodule ℂ (Mat d)} {X Y : Mat d}
    (h : ∀ z : ℂ, z • X + star z • Y ∈ V) : X ∈ V := by
  have h₁ := h 1
  rw [star_one, one_smul, one_smul] at h₁
  have h₂ := V.smul_mem (-Complex.I) (h Complex.I)
  rw [Complex.star_def, Complex.conj_I, smul_add, smul_smul, smul_smul,
    neg_mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul] at h₂
  have he : X = (2 : ℂ)⁻¹ • ((X + Y) + (X + -Y)) := by module
  rw [he]
  exact V.smul_mem _ (V.add_mem h₁ h₂)

theorem scalar_of_unique {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hu : ∀ σ, M.Stationary σ → σ = ρ) : M.ScalarCommutant := by
  intro B hB
  let V := Submodule.span ℂ ({ρ.m} : Set (Mat d))
  have hv (C : Mat d) (hc : M.JointCommutant C) : C * ρ.m * Cᴴ ∈ V :=
    Submodule.mem_span_singleton.mpr (M.positive_fixed hu
      (ρ.psd.mul_mul_conjTranspose_same C) (M.commutant_stationary hc h))
  have hX : B * ρ.m ∈ V := by
    apply polarize_mem (Y := ρ.m * Bᴴ)
    intro z
    have he : z • (B * ρ.m) + star z • (ρ.m * Bᴴ) =
        (1 + z • B) * ρ.m * (1 + z • B)ᴴ - ρ.m -
          (z * star z) • (B * ρ.m * Bᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    rw [he]
    exact V.sub_mem (V.sub_mem (hv _ (M.joint_affine hB z))
      (Submodule.subset_span (Set.mem_singleton _))) (V.smul_mem _ (hv B hB))
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hX
  refine ⟨z, hp.isUnit.mul_right_cancel ?_⟩
  rw [smul_mul_assoc, one_mul, hz]

theorem unique_iff_scalar {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef) :
    (∀ σ, M.Stationary σ → σ = ρ) ↔ M.ScalarCommutant :=
  ⟨M.scalar_of_unique h hp, fun hc _ hσ => M.unique_stationary h hp hc hσ⟩

end Model

end QM.Lindblad
end
