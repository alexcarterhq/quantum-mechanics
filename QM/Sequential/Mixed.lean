module

public import QM.Sequential
public import QM.Measurement
import Mathlib.Tactic.Linarith

/-!
# The quantum union bound for mixed states

A signal at some stage is an effect. Its expectation in any state,
including any density operator in infinite dimension, is at most four
times the sum of the original individual probabilities.
-/

@[expose] public section
noncomputable section
namespace QM.Sequential

open ProbabilisticTheory QuantumMechanics ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The initial-state observable for seeing a first signal. -/
def response (ps : List (Test H)) : H →L[ℂ] H := 1 - star (survivor ps) * survivor ps

def testSum : List (Test H) → (H →L[ℂ] H)
  | [] => 0
  | P :: ps => P.val + testSum ps

theorem response_inner (ps : List (Test H)) (x : H) :
    ⟪response ps x, x⟫_ℂ = (detect ps x : ℂ) := by
  rw [response, sub_apply, one_apply_eq_self, mul_apply_eq_comp, star_eq_adjoint,
    inner_sub_left, adjoint_inner_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [detect, Complex.ofReal_sub, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]

theorem testSum_inner (ps : List (Test H)) (x : H) :
    ⟪testSum ps x, x⟫_ℂ = (budget x ps : ℂ) := by
  induction ps with
  | nil => simp [testSum, budget]
  | cons P ps ih =>
    have he := adjoint_inner_right P.val x x
    rw [← star_eq_adjoint, P.property.isSelfAdjoint.star_eq] at he
    rw [testSum, add_apply, inner_add_left, ih, ← he, Projective.expectation P.property,
      budget, Complex.ofReal_add]

theorem response_nonneg (ps : List (Test H)) : 0 ≤ response ps := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  rw [response_inner, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, detect_nonneg ps x⟩

theorem response_le_one (ps : List (Test H)) : response ps ≤ 1 :=
  sub_le_self _ (star_mul_self_nonneg _)

/-- Even a long noncommuting protocol is represented by one binary effect. -/
def someSignal (ps : List (Test H)) : (quantum H).Effect :=
  ⟨⟨response ps, IsSelfAdjoint.of_nonneg (response_nonneg ps)⟩,
    response_nonneg ps, response_le_one ps⟩

theorem response_le (ps : List (Test H)) : response ps ≤ (4 : ℂ) • testSum ps := by
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro x
  rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, testSum_inner, response_inner]
  simp only [map_ofNat, RCLike.re_to_complex]
  rw [show (4 : ℂ) * (budget x ps : ℂ) - (detect ps x : ℂ) =
    ((4 * budget x ps - detect ps x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  exact ⟨rfl, sub_nonneg.mpr (union_bound ps x)⟩

def total (ω : (quantum H).State) : List (Test H) → ℝ
  | [] => 0
  | P :: ps => Measurement.born ω (Effect.ofProjection P.property) + total ω ps

theorem total_eq (ω : (quantum H).State) (ps : List (Test H)) :
    ω.extend (testSum ps) = (total ω ps : ℂ) := by
  induction ps with
  | nil => simp [testSum, total]
  | cons P ps ih =>
    have h : ω.extend P.val =
        (Measurement.born ω (Effect.ofProjection P.property) : ℂ) :=
      State.extend_apply ω (Effect.ofProjection P.property)
    rw [testSum, map_add, h, ih, total, Complex.ofReal_add]

theorem union_bound_state (ω : (quantum H).State) (ps : List (Test H)) :
    Measurement.born ω (someSignal ps) ≤ 4 * total ω ps := by
  have h := OrderHomClass.mono ω.extend (response_le ps)
  have he : ω.extend (response ps) = (Measurement.born ω (someSignal ps) : ℂ) :=
    State.extend_apply ω (someSignal ps)
  rw [he, map_smul, total_eq, smul_eq_mul] at h
  simpa using (Complex.le_def.mp h).1

/-- Gao's bound for the same error threshold on each test.
No independent copies of the state are assumed. -/
theorem union_bound_mixed (ω : (quantum H).State) (ps : List (Test H)) {ε : ℝ}
    (he : ∀ P ∈ ps, Measurement.born ω (Effect.ofProjection P.property) ≤ ε) :
    Measurement.born ω (someSignal ps) ≤ 4 * ps.length * ε := by
  have h : total ω ps ≤ ps.length * ε := by
    induction ps with
    | nil => simp [total]
    | cons P ps ih =>
      rw [total, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [he P (by simp), ih (fun Q hQ => he Q (List.mem_cons_of_mem _ hQ))]
  linarith [union_bound_state ω ps]

/-- Density-operator form, with the probability of the surviving branch
given by tr(SρS*) for the ordered product S of complementary projections. -/
theorem survivor_probability (ρ : DensityOperator H) (ps : List (Test H)) :
    Measurement.born ρ.toState (someSignal ps) =
      1 - ((survivor ps • ρ.val).mulRight (star (survivor ps))).trace.re := by
  have he : ρ.toState.extend (response ps) =
      (Measurement.born ρ.toState (someSignal ps) : ℂ) :=
    State.extend_apply ρ.toState (someSignal ps)
  rw [response, map_sub, State.extend_one, DensityOperator.extend_toState,
    TraceClass.trace_mulRight, ← smul_smul, ← TraceClass.trace_mulRight] at he
  exact (congrArg Complex.re he).symm

end QM.Sequential
