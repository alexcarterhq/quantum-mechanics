module

public import QM.Lindblad.Return
public import QM.Lindblad.Statistics

/-!
# Initial escape from a pure state

The initial loss rate of the survival probability is the sum of
the squared Hilbert–Schmidt norms of the outgoing jump blocks.
This criterion concerns only the linear term in time.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

def outgoing (P L : Mat d) : Mat d := (1 - P) * L * P

def hsSq (X : Mat d) : ℝ := (Xᴴ * X).trace.re

omit [DecidableEq d] in
theorem hsSq_nonneg (X : Mat d) : 0 ≤ hsSq X :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

omit [DecidableEq d] in
theorem hsSq_eq_zero (X : Mat d) : hsSq X = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp [hsSq]⟩
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext h
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm

omit [DecidableEq d] in
theorem trace_compress {P : Mat d} (hp : P * P = P) (X : Mat d) :
    (P * X * P).trace = (X * P).trace := by
  rw [Matrix.trace_mul_cycle, hp, Matrix.trace_mul_comm]

theorem outgoing_trace {P : Mat d} (hp : P * P = P) (hh : Pᴴ = P) (L : Mat d) :
    ((outgoing P L)ᴴ * outgoing P L).trace =
      (Lᴴ * L * P).trace - (L * P * Lᴴ * P).trace := by
  have he : (outgoing P L)ᴴ * outgoing P L =
      P * (Lᴴ * ((1-P)*(1-P)) * L) * P := by
    simp only [outgoing, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hh, mul_assoc]
  have hc : (1-P) * (1-P) = 1-P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hp, sub_self, sub_zero]
  rw [he, hc, trace_compress hp, mul_sub, mul_one, sub_mul, sub_mul, Matrix.trace_sub]
  rw [mul_assoc (Lᴴ * P) L P, Matrix.trace_mul_comm (Lᴴ * P) (L * P), mul_assoc (L * P)]

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

def escape (P : Mat d) : ℝ := ∑ i, hsSq (outgoing P (M.jump i))

theorem escape_nonneg (P : Mat d) : 0 ≤ M.escape P :=
  Finset.sum_nonneg (fun _ _ => hsSq_nonneg _)

theorem escape_eq_zero (P : Mat d) :
    M.escape P = 0 ↔ ∀ i, (1 - P) * M.jump i * P = 0 := by
  rw [escape, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hsSq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, hsSq_eq_zero, outgoing]

theorem escape_trace {P : Mat d} (hp : P * P = P) (hh : Pᴴ = P) :
    (M.generator P * P).trace.re = -M.escape P := by
  have ht : (M.generator P * P).trace =
      -∑ i, ((outgoing P (M.jump i))ᴴ * outgoing P (M.jump i)).trace := by
    rw [generator_apply, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add,
      mul_assoc M.drift P P, hp, trace_compress hp, ← Matrix.trace_add, ← add_mul,
      M.drift_sum, neg_mul, Matrix.trace_neg, gain_apply, loss, Finset.sum_mul,
      Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    simp_rw [outgoing_trace hp hh]
    rw [Finset.sum_sub_distrib]
    abel
  rw [ht, Complex.neg_re, Complex.re_sum]
  rfl

theorem return_derivative (ψ : Ket d) :
    HasDerivAt (M.weight (returnTest ψ) (MState.pure ψ) true)
      (-M.escape (MState.pure ψ).m) 0 := by
  have ht := M.weight_derivative (returnTest ψ) (MState.pure ψ) true 0
  rw [M.flow_zero, one_apply_eq_self, ← M.generator_duality] at ht
  rw [← M.escape_trace (show (MState.pure ψ).m * (MState.pure ψ).m =
    (MState.pure ψ).m from MState.pure_mul_self ψ) (MState.pure ψ).Hermitian.eq]
  exact ht

theorem escape_rate (ψ : Ket d) :
    Tendsto (fun t : ℝ => (1 - ((returnTest ψ).measure
      (M.channel t.toNNReal (MState.pure ψ)) true : ℝ)) / t)
      (𝓝[>] 0) (𝓝 (M.escape (MState.pure ψ).m)) := by
  have ht := (M.return_derivative ψ).tendsto_slope_zero_right.neg
  rw [neg_neg] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have he := M.weight_eq t.toNNReal (returnTest ψ) (MState.pure ψ) true
  rw [Real.coe_toNNReal _ ht'.le] at he
  have h₀ := M.weight_eq 0 (returnTest ψ) (MState.pure ψ) true
  rw [NNReal.coe_zero, M.channel_zero, CPTPMap.id_MState, return_self] at h₀
  rw [zero_add, he, h₀, smul_eq_mul, ← mul_neg, neg_sub, div_eq_inv_mul]

end Model

end QM.Lindblad
end
