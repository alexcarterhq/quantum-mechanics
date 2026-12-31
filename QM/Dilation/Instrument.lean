module

public import QM.Dilation.Coupling
public import QM.Dilation.Trace

/-!
# The square-root instrument

One choice of state change for an unsharp effect E is ρ ↦ √E ρ √E.
A unitary interaction, a sharp pointer test and reading the selected
coordinate implement exactly this trace-class output operator.
Conditioning is defined only for outcomes with positive probability.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation
open ContinuousLinearMap QuantumMechanics
open scoped ComplexOrder

variable {ι H : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Observable
variable (M : Observable ι H)

def branch (i : ι) (T : TraceClass H) : TraceClass H := Instrument.branch (M.root i) T

theorem branch_push (i : ι) (T : TraceClass H) : M.branch i T = push (M.root i) T :=
  (push_selfAdjoint (M.root_selfAdjoint i) T).symm

theorem branch_operator (i : ι) (T : TraceClass H) :
    (M.branch i T).toOperator = M.root i * T.toOperator * M.root i := rfl

theorem branch_nonneg (i : ι) (ρ : DensityOperator H) : 0 ≤ (M.branch i ρ.val).toOperator :=
  (M.root_selfAdjoint i).conjugate_nonneg ρ.property.1

theorem branch_trace (i : ι) (T : TraceClass H) :
    (M.branch i T).trace = (T.mulRight (M.op i)).trace := by
  rw [branch, Instrument.branch, TraceClass.trace_mulRight, smul_smul, root_mul_root,
    TraceClass.trace_mulRight]

theorem branch_born (i : ι) (ρ : DensityOperator H) :
    (M.branch i ρ.val).trace = (Measurement.born ρ.toState (M.effect i) : ℂ) := by
  have h := TraceClass.trace_nonneg (M.branch_nonneg i ρ)
  refine Complex.ext ?_ (Complex.nonneg_iff.mp h).2.symm
  rw [branch_trace, Complex.ofReal_re, Measurement.born_density]
  rfl

theorem branch_zero_iff (i : ι) (ρ : DensityOperator H) :
    M.branch i ρ.val = 0 ↔ Measurement.born ρ.toState (M.effect i) = 0 := by
  rw [← norm_eq_zero, TraceClass.norm_eq_trace_of_nonneg (M.branch_nonneg i ρ),
    M.branch_born, Complex.ofReal_re]

/-- A conditional density operator exists on every branch of positive weight. -/
def post (i : ι) (ρ : DensityOperator H) (h : 0 < Measurement.born ρ.toState (M.effect i)) :
    DensityOperator H :=
  ⟨(Measurement.born ρ.toState (M.effect i) : ℂ)⁻¹ • M.branch i ρ.val, by
    change 0 ≤ (Measurement.born ρ.toState (M.effect i) : ℂ)⁻¹ • (M.branch i ρ.val).toOperator
    apply nonneg_iff_isPositive.mpr
    apply (nonneg_iff_isPositive.mp (M.branch_nonneg i ρ)).smul_of_nonneg
    rw [← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr h.le, rfl⟩, by
    rw [map_smul, smul_eq_mul, M.branch_born, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')]⟩

theorem post_weighted (i : ι) (ρ : DensityOperator H)
    (h : 0 < Measurement.born ρ.toState (M.effect i)) :
    (Measurement.born ρ.toState (M.effect i) : ℂ) • (M.post i ρ h).val = M.branch i ρ.val :=
  smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') _

/-- Conditional statistics for a subsequent, possibly unsharp, test. -/
theorem joint_rule (i : ι) (ρ : DensityOperator H) (h : 0 < Measurement.born ρ.toState (M.effect i))
    (B : (ProbabilisticTheory.quantum H).Effect) :
    Measurement.born ρ.toState (M.effect i) * Measurement.born (M.post i ρ h).toState B =
      ((M.root i * (B : H →L[ℂ] H) * M.root i) • ρ.val).trace.re := by
  rw [← Instrument.branch_dual]
  change _ = ((B : H →L[ℂ] H) • M.branch i ρ.val).trace.re
  rw [← M.post_weighted i ρ h, smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Measurement.born_density (M.post i ρ h), TraceClass.trace_mulRight]

def discard (T : TraceClass H) : TraceClass H := ∑ i, M.branch i T

theorem trace_preserving (T : TraceClass H) : (M.discard T).trace = T.trace := by
  rw [discard, map_sum]
  simp_rw [M.branch_trace, TraceClass.trace_mulRight]
  rw [← map_sum, ← Finset.sum_smul, M.complete, one_smul]

def unread (ρ : DensityOperator H) : DensityOperator H :=
  ⟨M.discard ρ.val, by
    rw [discard, map_sum]
    exact Finset.sum_nonneg fun i _ => M.branch_nonneg i ρ,
    (M.trace_preserving ρ.val).trans ρ.property.2⟩

theorem unread_projective (P : Projective.Family ι H) (ρ : DensityOperator H) :
    (ofProjective P).unread ρ = Instrument.unread P ρ := by
  apply Subtype.ext
  change ∑ i, (ofProjective P).branch i ρ.val = ∑ i, Instrument.branch (P.event i) ρ.val
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [branch, (ofProjective P).root_of_sharp i (P.projection i)]
  rfl

/-- The state after loading the ready slot and applying the unitary interaction. -/
def coupled (T : TraceClass H) : TraceClass (Register (Option ι) H) :=
  push M.coupling (push (ready ι) T)

theorem coupled_record (T : TraceClass H) : M.coupled T = push M.record T := by
  rw [coupled, push_comp]
  exact congrArg (fun V => push V T) (ContinuousLinearMap.ext M.coupling_ready)

/-- The full unnormalized output remains in the selected pointer sector. -/
theorem pointer_branch (i : ι) (T : TraceClass H) :
    Instrument.branch (test (some i)) (M.coupled T) = push (slot (some i)) (M.branch i T) := by
  rw [← push_selfAdjoint (test_projection _).isSelfAdjoint, coupled, M.branch_push, push_comp,
    push_comp, push_comp]
  exact congrArg (fun V => push V T) (ContinuousLinearMap.ext (M.output_port i))

/-- Reading that sector gives the original square-root instrument exactly. -/
theorem implemented (i : ι) (T : TraceClass H) :
    push (coord (some i)) (Instrument.branch (test (some i)) (M.coupled T)) = M.branch i T := by
  rw [← push_selfAdjoint (test_projection _).isSelfAdjoint, coupled, push_comp, push_comp,
    push_comp, M.branch_push]
  exact congrArg (fun V => push V T) (M.kraus_port i)

end Observable
end QM.Dilation
