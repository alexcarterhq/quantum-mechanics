module

public import QM.Lindblad.Heisenberg

/-! # Dissipation identity and faithful states -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

open scoped MatrixOrder in
theorem faithful_square {ρ X : Mat d} (hp : ρ.PosDef) (ht : (ρ * (Xᴴ * X)).trace = 0) :
    X = 0 := by
  obtain ⟨C,hC⟩ : ∃ C : Mat d, ρ = Cᴴ * C :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hp.posSemidef)
  have he : X * Cᴴ = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← mul_assoc, Matrix.trace_mul_cycle, ← ht, hC]
    simp only [mul_assoc]
  apply hp.isUnit.mul_right_cancel
  rw [hC, ← mul_assoc, he, zero_mul, zero_mul]

theorem faithful_sum {ρ : Mat d} (hp : ρ.PosDef) {ι : Type*} [Fintype ι]
    (Y : ι → Mat d) (ht : (ρ * (∑ i, (Y i)ᴴ * Y i)).trace = 0) : ∀ i, Y i = 0 := by
  rw [Finset.mul_sum, Matrix.trace_sum] at ht
  have hn (i : ι) : 0 ≤ (ρ * ((Y i)ᴴ * Y i)).trace :=
    hp.posSemidef.trace_mul_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
  intro i
  exact faithful_square hp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hn j)).mp ht i (Finset.mem_univ i))

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

theorem heisenberg_adjoint (B : Mat d) :
    M.heisenberg Bᴴ = (M.heisenberg B)ᴴ := by
  rw [heisenberg_eq, heisenberg_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [add_comm (M.driftᴴ * Bᴴ)]

theorem dissipation (B C : Mat d) :
    M.heisenberg (Bᴴ * C) - (M.heisenberg B)ᴴ * C - Bᴴ * M.heisenberg C =
      ∑ i, (B * M.jump i - M.jump i * B)ᴴ * (C * M.jump i - M.jump i * C) := by
  have hh : Bᴴ * M.drift * C + Bᴴ * M.driftᴴ * C =
      -(∑ i, Bᴴ * ((M.jump i)ᴴ * M.jump i) * C) := by
    rw [← add_mul, ← mul_add, drift_sum, loss, mul_neg, neg_mul, Finset.mul_sum,
      Finset.sum_mul]
  rw [← heisenberg_adjoint, heisenberg_eq, heisenberg_eq, heisenberg_eq,
    add_mul, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [mul_assoc] at hh ⊢
  rw [show ∑ i, Bᴴ * ((M.jump i)ᴴ * (M.jump i * C)) =
    -(Bᴴ * (M.drift * C) + Bᴴ * (M.driftᴴ * C)) by rw [hh, neg_neg]]
  abel

theorem stationary_trace {ρ : MState d} (h : M.Stationary ρ) (B : Mat d) :
    (ρ.m * M.heisenberg B).trace = 0 := by
  rw [← generator_duality, (M.stationary_iff ρ).mp h, zero_mul, Matrix.trace_zero]

end Model

end QM.Lindblad
end
