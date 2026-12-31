module

public import QM.Lindblad.Structure.Unique

/-! # The finite-dimensional Lindblad generator theorem -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Equivalence of conditional complete positivity and a trace-annihilating
Hermiticity-preserving generator to a physical forward semigroup. -/
theorem channel_generator_iff (D : Super d) :
    (∀ t : ℝ, 0 ≤ t → CP (exp (t • D)) ∧ TP (exp (t • D))) ↔ Structure.Conditions D := by
  refine ⟨Structure.conditions_of_exponential, fun h => ?_⟩
  exact (Structure.exponential_iff ⟨1, one_pos⟩ D).mpr
    (Structure.represent _ h)

/-- Physicality of the exponential is equivalent to Lindblad form.
The energy and all jumps may simultaneously be chosen traceless. -/
theorem gksl (hbar : Hbar) (D : Super d) :
    (∀ t : ℝ, 0 ≤ t → CP (exp (t • D)) ∧ TP (exp (t • D))) ↔
    ∃ M : Model d (d × d), M.hbar = hbar ∧ Structure.Traceless M ∧ M.generator = D := by
  rw [channel_generator_iff]
  refine ⟨Structure.represent_traceless hbar, ?_⟩
  rintro ⟨M, -, -, rfl⟩
  exact Structure.conditions_of_model M

end QM.Lindblad
end
