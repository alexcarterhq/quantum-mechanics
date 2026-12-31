module

public import QM.Lindblad.Product
public import QuantumInfo.Channels.CPTP
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Complete positivity is closed in finite dimensions

We equip matrices with the Euclidean operator norm and superoperators
with the induced operator norm. The Choi criterion transports closedness
of the positive cone to the cone of completely positive maps.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

abbrev Mat (d : Type*) := Matrix d d ℂ
abbrev Super (d : Type*) [Fintype d] := Mat d →L[ℂ] Mat d

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev CP (T : Super d) : Prop := MatrixMap.IsCompletelyPositive T.toLinearMap
abbrev TP (T : Super d) : Prop := MatrixMap.IsTracePreserving T.toLinearMap

def choi : Super d →ₗ[ℂ] Mat (d × d) :=
  MatrixMap.choi_equiv.toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)

theorem cp_iff (T : Super d) : CP T ↔ (choi T).PosSemidef :=
  MatrixMap.choi_PSD_iff_CP_map T.toLinearMap

theorem cp_closed : IsClosed {T : Super d | CP T} := by
  have hp : IsClosed {X : Mat (d × d) | X.PosSemidef} := isClosed_setOfPred_posSemidef
  simpa only [Set.preimage_ofPred_eq, cp_iff] using
    hp.preimage (choi (d := d)).continuous_of_finiteDimensional

theorem cp_one : CP (1 : Super d) := MatrixMap.IsCompletelyPositive.id

theorem cp_mul {T S : Super d} (hT : CP T) (hS : CP S) : CP (T*S) := hS.comp hT

theorem cp_pow {T : Super d} (h : CP T) (n : ℕ) : CP (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact cp_one
  | succ n ih => rw [pow_succ]; exact cp_mul ih h

theorem cp_add {T S : Super d} (hT : CP T) (hS : CP S) : CP (T+S) := hT.add hS

theorem cp_scale {T : Super d} (h : CP T) {s : ℝ} (hs : 0 ≤ s) : CP (s • T) := by
  have he : s • T = (s : ℂ) • T := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply, smul_apply, Complex.coe_smul]
  rw [he]
  exact h.smul (Complex.zero_le_real.mpr hs)

theorem cp_sum {ι : Type*} [Fintype ι] {T : ι → Super d} (h : ∀ i, CP (T i)) :
    CP (∑ i, T i) := by
  change MatrixMap.IsCompletelyPositive ((ContinuousLinearMap.coeLM ℂ) (∑ i, T i))
  rw [map_sum]
  exact MatrixMap.IsCompletelyPositive.finset_sum h

def sandwich (A : Mat d) : Super d := (MatrixMap.conj A).toContinuousLinearMap

omit [DecidableEq d] in
theorem sandwich_apply (A X : Mat d) : sandwich A X = A * X * Aᴴ := rfl

theorem cp_sandwich (A : Mat d) : CP (sandwich A) := MatrixMap.conj_isCompletelyPositive A

/-- A completely positive tangent step generates a completely positive
semigroup. Individual steps need not preserve trace. -/
theorem cp_exponential {F : ℝ → Super d} {D : Super d} (h₀ : F 0 = 1)
    (hd : HasDerivAt F D 0) (hp : ∀ s, 0 ≤ s → CP (F s)) :
    CP (exp D) := by
  have ht := product_limit (E := Super d) (F := F) (D := D) h₀ hd
  refine cp_closed.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  exact cp_pow (hp (n:ℝ)⁻¹ (by positivity)) n

end QM.Lindblad
end
