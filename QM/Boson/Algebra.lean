module

public import QM.Boson.Orbital
import Mathlib.Tactic.Abel

/-! # Commutators and particle-number conservation under second quantization -/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem commutator_creator (A B : Matrix ι ι ℂ) (u : ι → ℂ) (x : core ι) :
    dGammaCore A (dGammaCore B (creator u x)) - dGammaCore B (dGammaCore A (creator u x)) =
      creator u (dGammaCore A (dGammaCore B x) - dGammaCore B (dGammaCore A x)) +
      creator ((A * B - B * A).mulVec u) x := by
  simp only [dGamma_creator, map_add, map_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    creator_sub]
  abel

/-- The one-body Lie algebra acts on the number-state span. -/
theorem dGammaCore_commutator (A B : Matrix ι ι ℂ) :
    dGammaCore A * dGammaCore B - dGammaCore B * dGammaCore A =
      dGammaCore (A * B - B * A) := by
  let C := A * B - B * A
  have h (n : Occupation ι) :
      dGammaCore A (dGammaCore B (e n)) - dGammaCore B (dGammaCore A (e n)) =
        dGammaCore C (e n) := by
    induction n using occupation_induction with
    | hz => simp
    | hu i n ih =>
      have he : dGammaCore A (dGammaCore B (creator (Pi.single i 1) (e n))) -
          dGammaCore B (dGammaCore A (creator (Pi.single i 1) (e n))) =
          dGammaCore C (creator (Pi.single i 1) (e n)) := by
        rw [commutator_creator, ih, dGamma_creator]
      rw [creator_single, cre_e, map_smul, map_smul, map_smul, map_smul,
        map_smul, ← smul_sub, root_succ] at he
      exact smul_right_injective (core ι) (Coherent.step_ne_zero _) he
  exact coreOp_ext h

omit [DecidableEq ι] in
/-- If an operator agrees with a formal matrix on its own domain, the
square-summable result lies in the corresponding maximal graph. -/
theorem le_maximal_of_coefficients {T : Operator ι} {A : CoreOp ι}
    (h : ∀ x : T.domain, ∀ n, T x n = row A x.val n) : T ≤ maximalAdjoint A := by
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨x, rfl⟩ := T.mem_graph_iff'.mp hp
  have hx : x.val ∈ (maximalAdjoint A).domain := by
    rw [maximal_domain_iff, ← funext (h x)]
    exact (T x).memℓp
  refine (maximalAdjoint A).mem_graph_iff.mpr ⟨⟨x.val, hx⟩, rfl, ?_⟩
  exact lp.ext (funext fun n => (maximal_apply _ _ n).trans (h x n).symm)

/-- The commutator of the closed operators is a restriction of the
maximal lift. The domains of the two products need not be maximal. -/
theorem dGamma_commutator_le (A B : Matrix ι ι ℂ) :
    commutator (dGamma A) (dGamma B) ≤ dGamma (A * B - B * A) := by
  apply le_maximal_of_coefficients
  intro x n
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← dGammaCore_commutator]
  exact commutator_apply (dGammaCore Aᴴ) (dGammaCore Bᴴ) x n

/-- Commutation on the intersection of the two ordered product domains. -/
theorem commutator_eq_zero_of_commute {A B : Matrix ι ι ℂ} (h : Commute A B)
    (x : (commutator (dGamma A) (dGamma B)).domain) :
    commutator (dGamma A) (dGamma B) x = 0 := by
  apply lp.ext
  funext n
  have he := commutator_apply (dGammaCore Aᴴ) (dGammaCore Bᴴ) x n
  rw [dGammaCore_commutator, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
    h.eq, sub_self] at he
  simpa [dGamma, row, dGammaCore] using he

theorem number_commutator (A : Matrix ι ι ℂ)
    (x : (commutator (number ι) (dGamma A)).domain) :
    commutator (number ι) (dGamma A) x = 0 := by
  have he : ∀ y : (commutator (number ι) (dGamma A)).domain,
      commutator (number ι) (dGamma A) y = 0 := by
    rw [← dGamma_identity]
    exact commutator_eq_zero_of_commute (Commute.one_left A)
  exact he x

end QM.Boson
end
