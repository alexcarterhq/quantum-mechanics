module

public import QM.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential sharp tests and the quantum union bound

Each test signals on its range. The only branch that continues is the
complementary outcome. Keeping it unnormalized records the joint probability
of seeing no signal so far. The projections need not commute. The error
budget is evaluated entirely on the original preparation.
-/

@[expose] public section
noncomputable section
namespace QM.Sequential

open Projective
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A binary test, specified by the projector for its positive response. -/
abbrev Test (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  {P : H →L[ℂ] H // IsStarProjection P}

/-- In the list `P :: ps` the first test performed is `P`. -/
def survivor : List (Test H) → (H →L[ℂ] H)
  | [] => 1
  | P :: ps => survivor ps * (1 - P.val)

/-- Sum of the original single-test signal weights. -/
def budget (x : H) : List (Test H) → ℝ
  | [] => 0
  | P :: ps => weight P.val x + budget x ps

/-- The weight of the event that at least one signal is observed. -/
def detect (ps : List (Test H)) (x : H) : ℝ := ‖x‖ ^ 2 - ‖survivor ps x‖ ^ 2

@[simp] theorem survivor_nil (x : H) : survivor [] x = x := rfl

@[simp] theorem survivor_cons (P : Test H) (ps : List (Test H)) (x : H) :
    survivor (P :: ps) x = survivor ps ((1 - P.val) x) := rfl

theorem survivor_append (ps qs : List (Test H)) :
    survivor (ps ++ qs) = survivor qs * survivor ps := by
  induction ps with
  | nil => simp [survivor]
  | cons P ps ih => simp only [List.cons_append, survivor, ih, mul_assoc]

@[simp] theorem detect_nil (x : H) : detect [] x = 0 := by simp [detect]

/-- The disjoint alternatives are a signal now or a first signal later. -/
theorem detect_cons (P : Test H) (ps : List (Test H)) (x : H) :
    detect (P :: ps) x = weight P.val x + detect ps ((1 - P.val) x) := by
  rw [detect, detect, survivor_cons, ← weight_add_complement P.property x]
  unfold weight
  ring

theorem detect_append (ps qs : List (Test H)) (x : H) :
    detect (ps ++ qs) x = detect ps x + detect qs (survivor ps x) := by
  simp only [detect, survivor_append, mul_apply_eq_comp]
  ring

theorem detect_nonneg (ps : List (Test H)) (x : H) : 0 ≤ detect ps x := by
  induction ps generalizing x with
  | nil => simp
  | cons P ps ih =>
    rw [detect_cons]
    exact add_nonneg (Projective.nonneg _ _) (ih _)

theorem probability (ps : List (Test H)) {x : H} (hx : ‖x‖ = 1) :
    detect ps x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨detect_nonneg _ _, ?_⟩
  rw [detect, hx, one_pow]
  exact sub_le_self _ (sq_nonneg _)

/-- An exact one-step identity for the distance to the original state. -/
theorem step (P : Test H) (x y : H) :
    ‖x - (1 - P.val) y‖ ^ 2 + ‖P.val (x - y)‖ ^ 2 =
      ‖x - y‖ ^ 2 + weight P.val x := by
  have ht (z : H) : ‖z‖ ^ 2 = ‖P.val z‖ ^ 2 + ‖(1 - P.val) z‖ ^ 2 :=
    (weight_add_complement P.property z).symm
  have h0 : P.val ((1 - P.val) y) = 0 := by
    rw [sub_apply, one_apply_eq_self, map_sub, project_twice P.property, sub_self]
  rw [ht (x - (1 - P.val) y), ht (x - y), map_sub P.val x ((1 - P.val) y), h0, sub_zero,
    map_sub (1 - P.val) x ((1 - P.val) y), project_twice P.property.one_sub,
    map_sub (1 - P.val) x y, weight]
  ring

private theorem signal_le (P : Test H) (x y : H) :
    weight P.val y ≤ 2 * weight P.val x + 2 * ‖P.val (x - y)‖ ^ 2 := by
  have hle : ‖P.val y‖ ≤ ‖P.val x‖ + ‖P.val (x - y)‖ := by
    simpa only [map_sub, sub_sub_cancel] using norm_sub_le (P.val x) (P.val (x - y))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  unfold weight
  nlinarith [sq_nonneg (‖P.val x‖ - ‖P.val (x - y)‖)]

private theorem distance_bound (ps : List (Test H)) (x y : H) :
    ‖x - survivor ps y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + budget x ps := by
  induction ps generalizing y with
  | nil => simp [budget]
  | cons P ps ih =>
    rw [survivor_cons, budget]
    linarith [step P x y, ih ((1 - P.val) y), sq_nonneg ‖P.val (x - y)‖]

/-- A gentle measurement estimate for the unnormalized all-negative branch. -/
theorem gentle (ps : List (Test H)) (x : H) :
    ‖x - survivor ps x‖ ^ 2 ≤ budget x ps := by
  simpa using distance_bound ps x x

private theorem combined (ps : List (Test H)) (x y : H) :
    detect ps y + 2 * ‖x - survivor ps y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 4 * budget x ps := by
  induction ps generalizing y with
  | nil => simp [budget]
  | cons P ps ih =>
    rw [detect_cons, survivor_cons, budget]
    linarith [step P x y, ih ((1 - P.val) y), signal_le P x y]

/-- Joint control of the signal probability and the remaining vector. -/
theorem detection_and_disturbance (ps : List (Test H)) (x : H) :
    detect ps x + 2 * ‖x - survivor ps x‖ ^ 2 ≤ 4 * budget x ps := by
  simpa using combined ps x x

/-- Gao's noncommutative union bound for arbitrary ordered sharp tests. -/
theorem union_bound (ps : List (Test H)) (x : H) : detect ps x ≤ 4 * budget x ps := by
  linarith [detection_and_disturbance ps x, sq_nonneg ‖x - survivor ps x‖]

theorem budget_le (ps : List (Test H)) (x : H) {ε : ℝ}
    (he : ∀ P ∈ ps, weight P.val x ≤ ε) : budget x ps ≤ ps.length * ε := by
  induction ps with
  | nil => simp [budget]
  | cons P ps ih =>
    rw [budget, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [he P (by simp), ih (fun Q hQ => he Q (List.mem_cons_of_mem _ hQ))]

theorem union_bound_uniform (ps : List (Test H)) (x : H) {ε : ℝ}
    (he : ∀ P ∈ ps, weight P.val x ≤ ε) : detect ps x ≤ 4 * ps.length * ε := by
  linarith [union_bound ps x, budget_le ps x he]

end QM.Sequential
