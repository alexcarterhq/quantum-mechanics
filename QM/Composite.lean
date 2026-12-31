module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.Entropy.VonNeumann
public import Mathlib.Data.Matrix.Basis

/-!
# Finite composite quantum systems

`MState A` is a positive trace-one matrix indexed by a finite orthonormal basis.
The trace convention is that `traceRight` discards the factor on the right.
The marginal calculations below hold on an arbitrary input, including an
entangled state. The local channels need only preserve trace for these
identities. Complete positivity ensures their outputs are physical states.
-/

@[expose] public section
noncomputable section
namespace QM.Composite

open scoped Kronecker RealInnerProductSpace

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- The reduced state reproduces expectations of every local observable. -/
theorem local_left (ρ : MState (A × B)) (X : Matrix A A ℂ) :
    (ρ.m * (X ⊗ₖ (1 : Matrix B B ℂ))).trace = (ρ.traceRight.m * X).trace :=
  Matrix.trace_mul_kron_one_right ρ.m X

theorem local_right (ρ : MState (A × B)) (Y : Matrix B B ℂ) :
    (ρ.m * ((1 : Matrix A A ℂ) ⊗ₖ Y)).trace = (ρ.traceLeft.m * Y).trace :=
  Matrix.trace_mul_one_kron_right ρ.m Y

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
private theorem discard_right (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (X ⊗ₖ Y).traceRight = Y.trace • X := by
  ext i j
  simp [Matrix.traceRight, Matrix.trace, Matrix.kroneckerMap_apply, Finset.mul_sum,
    mul_comm]

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem discard_left (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (X ⊗ₖ Y).traceLeft = X.trace • Y := by
  ext i j
  simp [Matrix.traceLeft, Matrix.trace, Matrix.kroneckerMap_apply, Finset.sum_mul]

omit [Fintype C] [DecidableEq C] in
/-- It suffices to check equalities of linear quantum operations on simple
tensors, since every matrix unit is such a tensor. -/
theorem ext_kron {F G : MatrixMap (A × B) C ℂ}
    (h : ∀ X : Matrix A A ℂ, ∀ Y : Matrix B B ℂ, F (X ⊗ₖ Y) = G (X ⊗ₖ Y)) :
    F = G := by
  apply LinearMap.ext
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => rw [map_add, map_add, hX, hY]
  | h_std_basis i j z =>
    rcases i with ⟨i, k⟩
    rcases j with ⟨j, l⟩
    simpa only [Matrix.single_kronecker_single, mul_one] using
      h (Matrix.single i j z) (Matrix.single k l 1)

/-- Discarding the second output factors through discarding the second input. -/
theorem discard_right_map (F : MatrixMap A C ℂ) (G : MatrixMap B D ℂ)
    (hG : G.IsTracePreserving) (ρ : Matrix (A × B) (A × B) ℂ) :
    ((F.kron G) ρ).traceRight = F ρ.traceRight := by
  let L := (CPTPMap.traceRight (d₁ := C) (d₂ := D)).map ∘ₗ (F.kron G)
  let R := F ∘ₗ (CPTPMap.traceRight (d₁ := A) (d₂ := B)).map
  have h : L = R := by
    apply ext_kron
    intro X Y
    change ((F.kron G) (X ⊗ₖ Y)).traceRight = F (X ⊗ₖ Y).traceRight
    rw [MatrixMap.kron_map_of_kron_state, discard_right, discard_right, hG Y, map_smul]
  exact DFunLike.congr_fun h ρ

theorem discard_left_map (F : MatrixMap A C ℂ) (G : MatrixMap B D ℂ)
    (hF : F.IsTracePreserving) (ρ : Matrix (A × B) (A × B) ℂ) :
    ((F.kron G) ρ).traceLeft = G ρ.traceLeft := by
  let L := (CPTPMap.traceLeft (d₁ := C) (d₂ := D)).map ∘ₗ (F.kron G)
  let R := G ∘ₗ (CPTPMap.traceLeft (d₁ := A) (d₂ := B)).map
  have h : L = R := by
    apply ext_kron
    intro X Y
    change ((F.kron G) (X ⊗ₖ Y)).traceLeft = G (X ⊗ₖ Y).traceLeft
    rw [MatrixMap.kron_map_of_kron_state, discard_left, discard_left, hF X, map_smul]
  exact DFunLike.congr_fun h ρ

theorem marginals (F : CPTPMap A C) (G : CPTPMap B D) (ρ : MState (A × B)) :
    ((F.prod G) ρ).traceRight = F ρ.traceRight ∧
    ((F.prod G) ρ).traceLeft = G ρ.traceLeft := by
  constructor
  · exact MState.ext_m (discard_right_map F.map G.map G.TP ρ.m)
  · exact MState.ext_m (discard_left_map F.map G.map F.TP ρ.m)

theorem no_signal_to_left (G : CPTPMap B D) (ρ : MState (A × B)) :
    (((CPTPMap.id (dIn := A)).prod G) ρ).traceRight = ρ.traceRight :=
  ((marginals (CPTPMap.id (dIn := A)) G ρ).1).trans (CPTPMap.id_MState _)

theorem no_signal_to_right (F : CPTPMap A C) (ρ : MState (A × B)) :
    ((F.prod (CPTPMap.id (dIn := B))) ρ).traceLeft = ρ.traceLeft :=
  ((marginals F (CPTPMap.id (dIn := B)) ρ).2).trans (CPTPMap.id_MState _)

/-- A local unread measurement, including one with noncommuting effects, cannot
change the probability distribution of a distant detector. -/
theorem measurements_no_signal (ρ : MState (A × B)) (L : POVM C A) (R : POVM D B) :
    L.measure (((CPTPMap.id (dIn := A)).prod R.measureForget) ρ).traceRight =
      L.measure ρ.traceRight ∧
    R.measure ((L.measureForget.prod (CPTPMap.id (dIn := B))) ρ).traceLeft =
      R.measure ρ.traceLeft := by
  rw [no_signal_to_left, no_signal_to_right]
  exact ⟨rfl, rfl⟩

omit [DecidableEq C] in
/-- General finite POVM outcome probabilities obey the trace rule. -/
theorem born (E : POVM C A) (ρ : MState A) (i : C) :
    (E.measure ρ i : ℝ) = (ρ.m * (E.mats i).mat).trace.re := by
  rw [Matrix.trace_mul_comm]
  rfl

/-- The complete classical record can be recovered by discarding the
post-measurement system of the positive-square-root instrument. -/
theorem instrument_record (E : POVM C A) (ρ : MState A) :
    (E.measurementMap ρ).traceLeft = MState.ofClassical (E.measure ρ) :=
  E.traceLeft_measurementMap_eq_measure ρ

omit [DecidableEq C] in
/-- One spectral ensemble works for all POVMs and all outcomes at once. -/
theorem spectral_ensemble (ρ : MState A) :
    ∃ ψ : A → Ket A,
      ρ.M = ∑ i, (ρ.spectrum i : ℝ) • (MState.pure (ψ i)).M ∧
      ∀ (E : POVM C A) (k : C), (E.measure ρ k : ℝ) =
        ∑ i, (ρ.spectrum i : ℝ) * (E.measure (MState.pure (ψ i)) k : ℝ) := by
  obtain ⟨ψ, hψ⟩ := ρ.spectralDecomposition
  refine ⟨ψ, hψ, fun E k => ?_⟩
  change ⟪E.mats k, ρ.M⟫ = ∑ i, (ρ.spectrum i : ℝ) *
    ⟪E.mats k, (MState.pure (ψ i)).M⟫
  rw [hψ, inner_sum]
  exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _

end QM.Composite
