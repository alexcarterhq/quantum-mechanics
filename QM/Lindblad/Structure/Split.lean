module

public import QM.Lindblad.Structure.Tangent
import Mathlib.Tactic.Module

/-! # Extracting the CP and drift parts of a generator from its Choi matrix -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Structure

variable {d : Type*} [Fintype d] [DecidableEq d]

def column (C : Mat (d × d)) : Mat (d × d) :=
  C * line d - (2 : ℂ)⁻¹ • (line d * C * line d)

theorem column_split {C : Mat (d × d)} (h : C.IsHermitian) :
    C = column C + (column C)ᴴ + complement d * C * complement d := by
  rw [column, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    h.eq, line_adjoint, complement, sub_mul, one_mul, mul_sub, mul_one, sub_mul]
  simp only [mul_assoc, star_inv₀, star_ofNat]
  module

def driftOf (D : Super d) : Mat d :=
  contract ((Fintype.card d : ℂ)⁻¹ •
    (choi D - (2 : ℂ)⁻¹ • (line d * choi D)))

theorem driftOf_choi (D : Super d) :
    choi (left (driftOf D)) = column (choi D) := by
  rw [driftOf, ← mul_omega, column, smul_mul_assoc, sub_mul, smul_mul_assoc]
  simp only [line, mul_smul_comm, smul_mul_assoc]
  module

def noise (D : Super d) : Super d :=
  (MatrixMap.of_choi_matrix (complement d * choi D * complement d)).toContinuousLinearMap

theorem noise_choi (D : Super d) :
    choi (noise D) = complement d * choi D * complement d :=
  MatrixMap.map_choi_inv _

theorem noise_cp {D : Super d} (h : Conditions D) : CP (noise D) := by
  rw [cp_iff, noise_choi]
  exact h.positive

theorem drift_noise {D : Super d} (h : Conditions D) :
    D = left (driftOf D) + right (driftOf D)ᴴ + noise D := by
  apply choi_injective
  rw [map_add, map_add, noise_choi, choi_right_adjoint, driftOf_choi]
  exact column_split h.hermitian

theorem noise_kraus {D : Super d} (h : Conditions D) :
    ∃ K : d × d → Mat d, ∀ X, noise D X = ∑ i, K i * X * (K i)ᴴ := by
  obtain ⟨K,hK⟩ := MatrixMap.IsCompletelyPositive.exists_kraus _ (noise_cp h)
  refine ⟨K, fun X => ?_⟩
  change (noise D).toLinearMap X = _
  rw [hK, MatrixMap.of_kraus, LinearMap.sum_apply]
  rfl

theorem drift_noise_apply {D : Super d} (h : Conditions D) (X : Mat d) :
    D X = driftOf D * X + X * (driftOf D)ᴴ + noise D X := by
  conv => lhs; rw [drift_noise h]
  rw [add_apply, add_apply]
  rfl

theorem drift_sum {D : Super d} (h : Conditions D) {ι : Type*} [Fintype ι]
    {K : ι → Mat d} (hK : ∀ X, noise D X = ∑ i, K i * X * (K i)ᴴ) :
    driftOf D + (driftOf D)ᴴ = -∑ i, (K i)ᴴ * K i := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  have he := h.trace X
  rw [drift_noise_apply h, hK, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm X (driftOf D)ᴴ, ← Matrix.trace_add, ← add_mul] at he
  rw [neg_mul, Matrix.trace_neg, Finset.sum_mul, Matrix.trace_sum]
  rw [Matrix.trace_sum] at he
  exact (eq_neg_of_add_eq_zero_left he).trans (congrArg Neg.neg
    (Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _))

end Structure

end QM.Lindblad
end
