module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # A weak subsequence test for bounded Hilbert-space sequences -/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open Filter
open scoped InnerProductSpace Topology

/-- Weak compactness, in the form needed to test a sequence against all
point-evaluation kernels at once. -/
theorem weak_subsequence {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (g : ℕ → X)
    {R : ℝ} (hg : ∀ n, ‖g n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z : X, CauchySeq (fun n => ⟪z, g (φ n)⟫_ℂ) := by
  let x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ X (g n))
  have hx (n : ℕ) : x n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ X) R := by
    change dist (InnerProductSpace.toDual ℂ X (g n)) 0 ≤ R
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hg n
  obtain ⟨u, -, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℂ X 0 R hx
  refine ⟨φ, hφ, fun z => ?_⟩
  have hz := WeakDual.tendsto_iff_forall_eval_tendsto.mp ht z
  have hc := (Complex.continuous_conj.tendsto _).comp hz
  simpa only [Function.comp_def, x, StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply, inner_conj_symm] using hc.cauchySeq

end QM.Coulomb.Compact

end
