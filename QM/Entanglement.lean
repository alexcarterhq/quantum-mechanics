module

public import QM.Bell
public import QM.Composite
public import QM.Measurement
public import QuantumInfo.States.Entanglement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The same Bell pair as an amplitude, a density matrix and a bipartite state

The Hilbert-space and finite-matrix formalisms are connected by an equality
of their expectations for every complex matrix. Entropies use natural logarithms.
-/

@[expose] public section
noncomputable section
namespace QM.Composite
open scoped InnerProductSpace

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Coordinates in the chosen finite orthonormal basis. -/
def coordinates (x : EuclideanSpace ℂ A) (hx : ‖x‖ = 1) : Ket A :=
  ⟨x.ofLp, by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at h
    exact h.symm⟩

/-- Agreement of ket expectations with the finite trace pairing, including
the order of conjugation in a complex Hilbert space. -/
theorem trace_pure (x : EuclideanSpace ℂ A) (hx : ‖x‖ = 1) (M : Matrix A A ℂ) :
    ((MState.pure (coordinates x hx)).m * M).trace = ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A)) M x⟫_ℂ := by
  rw [Matrix.trace_mul_comm, EuclideanSpace.inner_eq_star_dotProduct]
  change (M * (MState.pure (coordinates x hx)).m).trace = M.mulVec x.ofLp ⬝ᵥ star x.ofLp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    MState.pure_apply, Finset.sum_mul, mul_assoc]
  rfl

theorem born_pure (x : EuclideanSpace ℂ A) (hx : ‖x‖ = 1) (M : Matrix A A ℂ)
    (hp : IsStarProjection ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A)) M)) :
    ((MState.pure (coordinates x hx)).m * M).trace.re =
      Measurement.born (Measurement.ketDensity x hx).toState
        (ProbabilisticTheory.Effect.ofProjection hp) := by
  rw [Measurement.born_ketDensity, ProbabilisticTheory.Effect.coe_ofProjection, trace_pure]

/-- For a pure bipartite preparation, a reduced state is mixed exactly
when the original ket is entangled. -/
theorem entangled_iff_mixed (ψ : Ket (A × B)) :
    ψ.IsEntangled ↔ (MState.pure ψ).traceLeft.purity ≠ 1 := by
  unfold Ket.IsEntangled Ne
  rw [← MState.pure_separable_iff_IsProd, MState.pure_separable_iff_traceLeft_pure,
    ← MState.pure_iff_purity_one]
  exact not_congr (exists_congr fun _ => eq_comm)

theorem maximally_entangled_entropy [Nonempty A] :
    let ρ := MState.pure (Ket.MES A)
    Sᵥₙ ρ = 0 ∧ Sᵥₙ ρ.traceLeft = Real.log (Fintype.card A) ∧
      Sᵥₙ ρ.traceRight = Real.log (Fintype.card A) ∧
      qConditionalEnt ρ = -Real.log (Fintype.card A) := by
  dsimp only
  have hr : Sᵥₙ (MState.pure (Ket.MES A)).traceRight = Real.log (Fintype.card A) := by
    rw [traceRight_pure_MES, MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ]
  rw [qConditionalEnt, Sᵥₙ_of_pure_zero, Sᵥₙ_of_partial_eq, hr, zero_sub]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The state used for the explicit CHSH violation. -/
def pair : MState Bell.BasisIndex := MState.pure (coordinates Bell.phi Bell.norm_phi)

theorem bell_coordinates :
    coordinates Bell.phi Bell.norm_phi = Ket.MES (Fin 2) := by
  have hr : (Bell.r : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
    have hp : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [Bell.r]
    push_cast
    field_simp
    linear_combination hs
  apply Ket.ext
  rintro ⟨i, j⟩
  by_cases hij : i = j <;>
    simp [coordinates, Bell.phi, Ket.MES, Ket.apply, hij, hr]

theorem pair_eq : pair = MState.pure (Ket.MES (Fin 2)) := by rw [pair, bell_coordinates]

theorem pair_reduced : pair.traceRight = MState.uniform := by
  rw [pair_eq, traceRight_pure_MES]

theorem pair_entangled : ¬ pair.IsSeparable := by
  rw [pair_eq, MState.pure_separable_iff_IsProd]
  exact Ket.MES_isEntangled

theorem pair_entropy :
    Sᵥₙ pair = 0 ∧ Sᵥₙ pair.traceLeft = Real.log 2 ∧ Sᵥₙ pair.traceRight = Real.log 2 ∧
    qConditionalEnt pair = -Real.log 2 := by
  rw [pair_eq]
  simpa using (maximally_entangled_entropy (A := Fin 2))

theorem pair_expectation (M : Bell.Joint) :
    (pair.m * M).trace.re = Bell.mean Bell.phi M :=
  congrArg Complex.re (trace_pure Bell.phi Bell.norm_phi M)

end QM.Composite
