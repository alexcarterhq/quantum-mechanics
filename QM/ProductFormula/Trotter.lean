module

public import QM.ProductFormula.Estimate
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Lie–Trotter splitting with a commutator error

For real positive or negative time, the error in operator norm is bounded by
t² ‖AB−BA‖ / (2n ħ²). The bound has no dependence on dimension. It vanishes
exactly for commuting summands at nonzero times, even for a single step.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Perturbation Filter MeasureTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (h : Hbar) (A B : H →L[ℂ] H)

/-- Apply the evolution for B first and then A, each for the step duration. -/
def split (s : ℝ) : H →L[ℂ] H := evolve h A s * evolve h B s

theorem split_contraction (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (s : ℝ) :
    ‖split h A B s‖ ≤ 1 :=
  (left_contraction (norm_evolve_le_one h A ha s) _).trans (norm_evolve_le_one h B hb s)

private theorem split_commutator (ha : IsSelfAdjoint A) (s : ℝ) :
    ‖evolve h A s * generator h B - generator h B * evolve h A s‖ ≤
      ‖A * B - B * A‖ / h.val ^ 2 * |s| := by
  have he : A * generator h B - generator h B * A = generator h (A * B - B * A) := by
    simp only [generator, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hcomm := commutator_bound h A (generator h B) ha s
  rw [commutator_generator, he, norm_generator, norm_generator] at hcomm
  exact hcomm.trans (le_of_eq (by simp only [div_eq_mul_inv]; ring))

theorem split_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ) :
    ‖split h A B t - evolve h (A + B) t‖ ≤
      ‖A * B - B * A‖ / h.val ^ 2 * (|t| ^ 2 / 2) := by
  let f := fun s => evolve h (A+B) (t-s) * evolve h A s * evolve h B s
  let g := fun s => evolve h (A+B) (t-s) *
    (evolve h A s * generator h B - generator h B * evolve h A s) * evolve h B s
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    refine (((backward_derivative h (A+B) t s).mul (evolve_derivative h A s)).mul
      (evolve_derivative h B s)).congr_deriv ?_
    have hsum : generator h (A+B) = generator h A + generator h B := smul_add _ _ _
    unfold g
    rw [hsum]
    noncomm_ring
  have hc : Continuous g := by
    have hu := evolve_continuous h A
    have hv := evolve_continuous h B
    exact (((evolve_continuous h (A+B)).comp (continuous_const.sub continuous_id)).mul
      ((hu.mul continuous_const).sub (continuous_const.mul hu))).mul hv
  have hi : split h A B t - evolve h (A+B) t = ∫ s in (0 : ℝ)..t, g s := by
    simpa [f, split] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) (hc.intervalIntegrable 0 t)).symm
  rw [hi]
  apply integral_linear_bound
  intro s
  exact (right_contraction (norm_evolve_le_one h B hb _) _).trans
    ((left_contraction (norm_evolve_le_one h (A+B) (ha.add hb) _) _).trans
      (split_commutator h A B ha s))

/-- The finite-step bound also controls the discrepancy on every unit input. -/
theorem trotter_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖split h A B (t / n) ^ n - evolve h (A+B) t‖ ≤
      ‖A * B - B * A‖ / h.val ^ 2 * (t ^ 2 / 2) / n := by
  have he := subdivision_error _ _ (split_contraction h A B ha hb)
    (norm_evolve_le_one h (A+B) (ha.add hb)) (split_error h A B ha hb) t hn
  rwa [evolve_power _ _ _ hn] at he

theorem trotter (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ) :
    Tendsto (fun n : ℕ => split h A B (t / n) ^ n) atTop (𝓝 (evolve h (A+B) t)) :=
  limit_of_error (fun _ hn => trotter_error h A B ha hb t hn)

/-- In particular, no splitting error occurs for commuting Hamiltonians. -/
theorem split_exact (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B) (t : ℝ) :
    split h A B t = evolve h (A+B) t := by
  have e := split_error h A B ha hb t
  rw [hc.eq, sub_self, norm_zero, zero_div, zero_mul] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

end QM.ProductFormula
