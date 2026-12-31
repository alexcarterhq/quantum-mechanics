module

public import QM.Lindblad.Fixed.Poisson

/-!
# From uniqueness of a faithful stationary density to scalar commutant

Invariance of BρB† for each element of the commutant gives the
converse by polarization. The jump list need not be linearly independent.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

omit [DecidableEq d] in
theorem joint_drift {B : Mat d} (h : M.JointCommutant B) : Commute B M.drift := by
  exact (h.1.smul_right _).sub_right ((Commute.sum_right _ _ _
    (fun i _ => (h.2 i).2.mul_right (h.2 i).1)).smul_right _)

omit [DecidableEq d] in
theorem generator_left {B : Mat d} (h : M.JointCommutant B) (X : Mat d) :
    M.generator (B * X) = B * M.generator X := by
  rw [generator_apply, generator_apply, gain_apply, gain_apply,
    mul_add, mul_add, Finset.mul_sum, ← mul_assoc M.drift B X,
    ← (M.joint_drift h).eq, mul_assoc B M.drift X, mul_assoc B X M.driftᴴ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc (M.jump i) B, ← (h.2 i).1.eq]
  simp only [mul_assoc]

omit [DecidableEq d] in
theorem generator_adjoint (X : Mat d) : M.generator Xᴴ = (M.generator X)ᴴ := by
  rw [generator_apply, generator_apply, gain_apply, gain_apply,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [add_comm (M.drift * Xᴴ)]

theorem commutant_stationary {B : Mat d} (hb : M.JointCommutant B)
    {ρ : MState d} (h : M.Stationary ρ) : M.generator (B * ρ.m * Bᴴ) = 0 := by
  have he : M.generator (B * ρ.m) = 0 := by
    rw [M.generator_left hb, (M.stationary_iff _).mp h, mul_zero]
  have ht : M.generator (ρ.m * Bᴴ) = 0 := by
    have hc := M.generator_adjoint (B * ρ.m)
    rwa [he, Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, ρ.Hermitian.eq] at hc
  rw [mul_assoc, M.generator_left hb, ht, mul_zero]

theorem positive_fixed {ρ : MState d} (hu : ∀ σ, M.Stationary σ → σ = ρ)
    {X : Mat d} (hp : X.PosSemidef) (hx : M.generator X = 0) :
    ∃ z : ℂ, z • ρ.m = X := by
  by_cases ht : X.trace = 0
  · exact ⟨0, by rw [zero_smul, hp.trace_eq_zero_iff.mp ht]⟩
  have ht' : 0 ≤ X.trace⁻¹ := by
    have hnon := Complex.nonneg_iff.mp hp.trace_nonneg
    have he : (X.trace.re : ℂ) = X.trace := Complex.ext rfl hnon.2
    rw [← he, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hnon.1)
  have hs := hp.smul ht'
  let σ : MState d := {
    M := ⟨_, hs.isHermitian⟩
    nonneg := HermitianMat.zero_le_iff.mpr hs
    tr := by
      apply (HermitianMat.trace_eq_one_iff (⟨_, hs.isHermitian⟩ : HermitianMat d ℂ)).mpr
      change (X.trace⁻¹ • X).trace = 1
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht] }
  have hσ : M.Stationary σ := by
    rw [M.stationary_iff]
    change M.generator (X.trace⁻¹ • X) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨X.trace, ?_⟩
  rw [← hu σ hσ]
  change X.trace • X.trace⁻¹ • X = X
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul]

omit [Fintype ι] in
theorem joint_affine {B : Mat d} (h : M.JointCommutant B) (z : ℂ) :
    M.JointCommutant (1 + z • B) := by
  exact ⟨(Commute.one_left _).add_left (h.1.smul_left z), fun i =>
    ⟨(Commute.one_left _).add_left ((h.2 i).1.smul_left z),
      (Commute.one_left _).add_left ((h.2 i).2.smul_left z)⟩⟩

end Model

end QM.Lindblad
end
