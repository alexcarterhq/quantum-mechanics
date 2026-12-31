module

public import QM.Pinching
public import QM.Measurement

/-!
# Projective instruments on trace-class states

The elementary state change is ρ ↦ PρP. Its trace gives the branch
probability. Summing over the projections gives the state for an unread
measurement. Cyclicity of the trace makes this operation dual to pinching
bounded observables. The Hilbert space may be infinite dimensional.
-/

@[expose] public section
noncomputable section

namespace QM.Instrument

open QuantumMechanics ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace
open Projective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : H →L[ℂ] H}

/-- A single, generally unnormalized output of the instrument. -/
def branch (P : H →L[ℂ] H) (T : TraceClass H) : TraceClass H :=
  TraceClass.mulRight P (P • T)

theorem branch_operator (P : H →L[ℂ] H) (T : TraceClass H) :
    (branch P T).toOperator = P * T.toOperator * P := rfl

theorem branch_nonneg (hp : IsStarProjection P) (ρ : DensityOperator H) :
    0 ≤ (branch P ρ.val).toOperator :=
  hp.isSelfAdjoint.conjugate_nonneg ρ.property.1

theorem branch_trace (hp : IsStarProjection P) (T : TraceClass H) :
    (branch P T).trace = (T.mulRight P).trace := by
  rw [branch, TraceClass.trace_mulRight, smul_smul, hp.isIdempotentElem.eq,
    TraceClass.trace_mulRight]

theorem branch_born (hp : IsStarProjection P) (ρ : DensityOperator H) :
    (branch P ρ.val).trace.re =
      Measurement.born ρ.toState (ProbabilisticTheory.Effect.ofProjection hp) := by
  rw [branch_trace hp, Measurement.born_density, ProbabilisticTheory.Effect.coe_ofProjection]

theorem branch_dual (P B : H →L[ℂ] H) (T : TraceClass H) :
    (B • branch P T).trace = ((P * B * P) • T).trace := by
  have he : B • branch P T = TraceClass.mulRight P (B • (P • T)) := by
    apply TraceClass.toOperator_injective
    change B * (P * T.toOperator * P) = B * (P * T.toOperator) * P
    rw [mul_assoc B]
  rw [he, TraceClass.trace_mulRight, smul_smul, smul_smul]

variable {ι : Type*} [Fintype ι] (M : Family ι H)

/-- Reading the outcome and forgetting it produces a sum of branches. -/
def discard (T : TraceClass H) : TraceClass H := ∑ i, branch (M.event i) T

theorem discard_operator (T : TraceClass H) :
    (discard M T).toOperator = M.pinch T.toOperator := by
  rw [discard, map_sum]
  rfl

theorem dual (B : H →L[ℂ] H) (T : TraceClass H) :
    (B • discard M T).trace = (M.pinch B • T).trace := by
  rw [discard, Finset.smul_sum, map_sum, Family.pinch, Finset.sum_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ => branch_dual (M.event i) B T

theorem discard_nonneg (ρ : DensityOperator H) :
    0 ≤ (discard M ρ.val).toOperator := by
  rw [discard, map_sum]
  exact Finset.sum_nonneg fun i _ => branch_nonneg (M.projection i) ρ

theorem trace_preserving (T : TraceClass H) : (discard M T).trace = T.trace := by
  have hp : M.pinch 1 = 1 := (M.fixed_iff _).mpr fun _ => Commute.one_right _
  simpa only [hp, one_smul] using dual M 1 T

theorem discard_twice (T : TraceClass H) : discard M (discard M T) = discard M T := by
  apply TraceClass.toOperator_injective
  rw [discard_operator, discard_operator, M.pinch_twice]

/-- The density operator with no conditioning and no accessible outcome label. -/
def unread (ρ : DensityOperator H) : DensityOperator H :=
  ⟨discard M ρ.val, discard_nonneg M ρ, (trace_preserving M ρ.val).trans ρ.property.2⟩

theorem unread_operator (ρ : DensityOperator H) :
    (unread M ρ).val.toOperator = ∑ i, M.event i * ρ.val.toOperator * M.event i :=
  discard_operator M ρ.val

theorem unread_twice (ρ : DensityOperator H) : unread M (unread M ρ) = unread M ρ :=
  Subtype.ext (discard_twice M ρ.val)

/-- A second measurement has the same expectation on every density operator
precisely when its observable is fixed by the dual map. -/
theorem unchanged_iff (B : H →L[ℂ] H) :
    (∀ ρ : DensityOperator H, ((unread M ρ).val.mulRight B).trace = (ρ.val.mulRight B).trace) ↔
      M.pinch B = B := by
  simp only [unread, TraceClass.trace_mulRight, dual]
  constructor
  · intro he
    apply Family.from_expectations
    intro x hx
    have h := he (Measurement.ketDensity x hx)
    simpa only [Measurement.ketDensity, TraceClass.trace_smul_rankOne] using h
  · intro he ρ
    rw [he]

/-- Lüders' theorem in the density-operator formulation, for distinct labels. -/
theorem lueders (a : ι → ℝ) (ha : Function.Injective a) (B : H →L[ℂ] H) :
    (∀ ρ : DensityOperator H, ((unread M ρ).val.mulRight B).trace = (ρ.val.mulRight B).trace) ↔
      Commute (M.observable a) B :=
  (unchanged_iff M B).trans ((M.fixed_iff B).trans (M.commute_iff B a ha).symm)

/-- An operational form comparing actual Born probabilities for every outcome
of a second sharp apparatus and for all input density operators. -/
theorem lueders_probabilities {κ : Type*} [Fintype κ] (N : Family κ H)
    (a : ι → ℝ) (ha : Function.Injective a) (b : κ → ℝ) (hb : Function.Injective b) :
    (∀ (ρ : DensityOperator H) (j : κ),
      Measurement.born (unread M ρ).toState (ProbabilisticTheory.Effect.ofProjection (N.projection j)) =
        Measurement.born ρ.toState (ProbabilisticTheory.Effect.ofProjection (N.projection j))) ↔
      Commute (M.observable a) (N.observable b) := by
  have hreal (ρ : DensityOperator H) (j : κ) :
      (ρ.val.mulRight (N.event j)).trace =
        (Measurement.born ρ.toState (ProbabilisticTheory.Effect.ofProjection (N.projection j)) : ℂ) := by
    rw [← branch_trace (N.projection j), ← branch_born (N.projection j)]
    have hnn := TraceClass.trace_nonneg (branch_nonneg (N.projection j) ρ)
    exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm
  have he (j : κ) := lueders M a ha (N.event j)
  constructor
  · intro h
    apply Commute.symm
    apply (N.commute_iff (M.observable a) b hb).mpr
    intro j
    apply Commute.symm
    apply (he j).mp
    intro ρ
    rw [hreal, hreal, h]
  · intro h ρ j
    have h₁ := (N.commute_iff (M.observable a) b hb).mp h.symm j
    have h₂ := (he j).mpr h₁.symm ρ
    rw [hreal, hreal] at h₂
    exact Complex.ofReal_injective h₂

end QM.Instrument
