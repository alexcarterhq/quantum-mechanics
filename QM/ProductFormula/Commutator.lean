module

public import QM.ProductFormula.Estimate
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Two first-order expansions for a commutator with an exponential

Placing the first commutator on either side of the evolution gives the same
quadratic bound. Using opposite sides on two adjacent factors lets the leading
errors cancel in the symmetric splitting.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Perturbation Filter MeasureTheory NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator commutator AB − BA. -/
def bracket (A B : H →L[ℂ] H) := A * B - B * A

theorem bracket_flip (A B : H →L[ℂ] H) : bracket B A = -bracket A B :=
  (neg_sub _ _).symm

variable [CompleteSpace H] (h : Hbar) (A B : H →L[ℂ] H)

theorem forward_right (s : ℝ) :
    HasDerivAt (evolve h A) (evolve h A s * generator h A) s :=
  hasDerivAt_exp_smul_const (generator h A) s

theorem backward_left (t s : ℝ) :
    HasDerivAt (fun r => evolve h A (t-r)) (-(generator h A * evolve h A (t-s))) s :=
  (hasDerivAt_exp_smul_const' (generator h A) (t-s)).comp_const_sub t s

theorem expand_left (ha : IsSelfAdjoint A) (t : ℝ) :
    ‖bracket (evolve h A t) B - t • (evolve h A t * bracket (generator h A) B)‖ ≤
      ‖bracket (generator h A) (bracket (generator h A) B)‖ * (|t| ^ 2 / 2) := by
  let K := bracket (generator h A) B
  let f := fun s => -(evolve h A (t-s) * B * evolve h A s) - s • (evolve h A t * K)
  let g := fun s => evolve h A (t-s) * (K * evolve h A s - evolve h A s * K)
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    refine (((((backward_derivative h A t s).mul_const B).mul
      (evolve_derivative h A s)).neg).sub
      ((hasDerivAt_id' s).smul_const (evolve h A t * K))).congr_deriv ?_
    unfold g
    rw [one_smul, mul_sub, ← mul_assoc _ (evolve h A s) K, ← evolve_add, sub_add_cancel]
    unfold K bracket
    noncomm_ring
  have hu := evolve_continuous h A
  have hc : Continuous g :=
    (hu.comp (continuous_const.sub continuous_id)).mul
      ((continuous_const.mul hu).sub (hu.mul continuous_const))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  have eq : bracket (evolve h A t) B - t • (evolve h A t * K) = ∫ s in (0:ℝ)..t, g s := by
    rw [hi]
    simp only [f, sub_self, sub_zero, evolve_zero, one_mul, mul_one, zero_smul]
    unfold bracket
    abel
  rw [eq]
  apply integral_linear_bound
  intro s
  refine (left_contraction (norm_evolve_le_one h A ha _) _).trans ?_
  rw [norm_sub_rev]
  exact commutator_bound h A K ha s

theorem expand_right (ha : IsSelfAdjoint A) (t : ℝ) :
    ‖bracket (evolve h A t) B - t • (bracket (generator h A) B * evolve h A t)‖ ≤
      ‖bracket (generator h A) (bracket (generator h A) B)‖ * (|t| ^ 2 / 2) := by
  let K := bracket (generator h A) B
  let f := fun s => evolve h A s * B * evolve h A (t-s) - s • (K * evolve h A t)
  let g := fun s => (evolve h A s * K - K * evolve h A s) * evolve h A (t-s)
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    refine ((((forward_right h A s).mul_const B).mul
      (backward_left h A t s)).sub
      ((hasDerivAt_id' s).smul_const (K * evolve h A t))).congr_deriv ?_
    unfold g
    rw [one_smul, sub_mul, mul_assoc K, ← evolve_add, add_sub_cancel]
    unfold K bracket
    noncomm_ring
  have hu := evolve_continuous h A
  have hc : Continuous g :=
    ((hu.mul continuous_const).sub (continuous_const.mul hu)).mul
      (hu.comp (continuous_const.sub continuous_id))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  have eq : bracket (evolve h A t) B - t • (K * evolve h A t) = ∫ s in (0:ℝ)..t, g s := by
    rw [hi]
    simp only [f, sub_self, sub_zero, evolve_zero, one_mul, mul_one, zero_smul]
    unfold bracket
    abel
  rw [eq]
  apply integral_linear_bound
  intro s
  exact (right_contraction (norm_evolve_le_one h A ha _) _).trans (commutator_bound h A K ha s)

end QM.ProductFormula
