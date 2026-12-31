module

public import QM.Dilation.Basic

/-!
# Transporting trace-class operators between Hilbert spaces

The pointer may live on a larger Hilbert space than the input system.
Rank-one expansions give the trace duality for rectangular maps, without
a finite-rank or separability assumption on either space.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation

open ContinuousLinearMap InnerProductSpace QuantumMechanics
open scoped ComplexOrder InnerProductSpace

variable {H K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

variable (V : H →L[ℂ] K)

private def sandwich : (H →L[ℂ] H) →L[ℂ] K →L[ℂ] K :=
  (compL ℂ K H K V).comp ((compL ℂ K H H).flip (adjoint V))

private theorem sandwich_apply (B : H →L[ℂ] H) :
    sandwich V B = V.comp (B.comp (adjoint V)) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
private theorem summable_norm_map {x : ℕ → H} (hx : Summable fun j => ‖x j‖ ^ 2) :
    Summable fun j => ‖V (x j)‖ ^ 2 := by
  refine .of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) (hx.mul_left (‖V‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm _) 2

private theorem transfer_sum {x y : ℕ → H} {B : H →L[ℂ] H} (h : HasRankOneSum x y B) :
    HasRankOneSum (V ∘ x) (V ∘ y) (V.comp (B.comp (adjoint V))) where
  left := summable_norm_map V h.left
  right := summable_norm_map V h.right
  hasSum := by
    simpa only [sandwich_apply, rankOne_comp, adjoint_adjoint, comp_rankOne,
      Function.comp_apply] using h.hasSum.mapL (sandwich V)

/-- The trace-class map T ↦ V T V†, possibly changing Hilbert space. -/
def push (T : TraceClass H) : TraceClass K :=
  TraceClass.ofOperator (V.comp (T.toOperator.comp (adjoint V))) <| by
    obtain ⟨x, y, h⟩ := T.isTraceClass
    exact ⟨_, _, transfer_sum V h⟩

theorem push_operator (T : TraceClass H) :
    (push V T).toOperator = V.comp (T.toOperator.comp (adjoint V)) := rfl

theorem push_comp (W : K →L[ℂ] L) (T : TraceClass H) :
    push W (push V T) = push (W.comp V) T := by
  apply TraceClass.toOperator_injective
  rw [push_operator, push_operator, push_operator, adjoint_comp]
  rfl

theorem push_nonneg {T : TraceClass H} (h : 0 ≤ T.toOperator) :
    0 ≤ (push V T).toOperator :=
  nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp h).conj_adjoint V)

/-- Trace duality between a preparation map and compression of observables. -/
theorem push_dual (B : K →L[ℂ] K) (T : TraceClass H) :
    (B • push V T).trace = (((adjoint V).comp (B.comp V)) • T).trace := by
  obtain ⟨x, y, h⟩ := T.isTraceClass
  rw [TraceClass.trace_eq_tsum (T := B • push V T) ((transfer_sum V h).mul_left B),
    TraceClass.trace_eq_tsum (T := ((adjoint V).comp (B.comp V)) • T)
      (h.mul_left ((adjoint V).comp (B.comp V)))]
  apply tsum_congr
  intro n
  simp only [Function.comp_apply, comp_apply, adjoint_inner_right]

theorem push_trace (T : TraceClass H) :
    (push V T).trace = (((adjoint V).comp V) • T).trace := by
  have h := push_dual V 1 T
  rw [one_smul, one_def, id_comp] at h
  exact h

theorem push_trace_of_isometry (hv : Isometry V) (T : TraceClass H) :
    (push V T).trace = T.trace := by
  rw [push_trace, V.isometry_iff_adjoint_comp_self.mp hv, one_smul]

theorem push_selfAdjoint {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (T : TraceClass H) :
    push A T = Instrument.branch A T := by
  apply TraceClass.toOperator_injective
  rw [push_operator, ← star_eq_adjoint, ha.star_eq]
  rfl

/-- Transport a density operator along an isometry. -/
def prepare (hv : Isometry V) (ρ : DensityOperator H) : DensityOperator K :=
  ⟨push V ρ.val, push_nonneg V ρ.property.1, (push_trace_of_isometry V hv ρ.val).trans ρ.property.2⟩

namespace Realization
variable {ι : Type*} [Fintype ι] {M : Observable ι H} (R : Realization M K)

/-- Every density operator produces exactly the same probabilities on the sharp pointer. -/
theorem pointer_born (ρ : DensityOperator H) (i : ι) :
    Measurement.born (prepare R.V R.isometry ρ).toState
      (ProbabilisticTheory.Effect.ofProjection (R.P.projection i)) =
      Measurement.born ρ.toState (M.effect i) := by
  rw [Measurement.born_density, ProbabilisticTheory.Effect.coe_ofProjection,
    TraceClass.trace_mulRight, R.born_density, TraceClass.trace_mulRight]
  exact congrArg Complex.re (push_dual R.V (R.P.event i) ρ.val)

end Realization
end QM.Dilation
