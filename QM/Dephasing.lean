module

public import QM.Composite
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A quantum dynamical semigroup

Phase noise is a classical mixture of the identity channel and conjugation
by Z. The real-time matrix formula is an analytic extension for calculating
derivatives. The physical channels use nonnegative rates and times. The
entrywise master equation has Lindblad generator γ(ZρZ−ρ)/2.
-/

@[expose] public section
noncomputable section
namespace QM.Dephasing

open scoped NNReal ComplexOrder Matrix Topology
open Filter

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- A random choice of two trace-preserving completely positive operations. -/
def mixture {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (F G : CPTPMap A B) (p : unitInterval) : CPTPMap A B where
  toLinearMap := ((p.val : ℂ) • F.map + (((1 - p.val : ℝ) : ℂ)) • G.map)
  cp := (F.cp.smul (Complex.zero_le_real.mpr p.2.1)).add
    (G.cp.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr p.2.2)))
  TP := F.TP.unit_linear G.TP (by push_cast; ring)

/-- Probability of applying the identity, with the complementary probability
assigned to the phase flip. -/
def stay (γ t : ℝ≥0) : unitInterval :=
  ⟨(1 + Real.exp (-(γ : ℝ) * (t : ℝ))) / 2, by
    constructor
    · positivity
    · have he : Real.exp (-(γ : ℝ) * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr γ.2) t.2)
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)⟩

/-- The channel is completely positive even in the presence of an ancilla. -/
def channel (γ t : ℝ≥0) : CPTPMap (Fin 2) (Fin 2) :=
  mixture CPTPMap.id (CPTPMap.ofUnitary Qubit.Z) (stay γ t)

def matrix (γ t : ℝ) (ρ : Mat) : Mat :=
  Matrix.of fun i j => if i = j then ρ i j else (Real.exp (-γ * t) : ℂ) * ρ i j

/-- The random phase flip leaves populations unchanged and damps coherences. -/
theorem channel_apply (γ t : ℝ≥0) (ρ : Mat) :
    (channel γ t).map ρ = matrix γ t ρ := by
  change ((stay γ t).val : ℂ) • ρ + (((1 - (stay γ t).val : ℝ) : ℂ)) •
    (Qubit.Z.val * ρ * Qubit.Z.val.conjTranspose) = _
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [matrix, Qubit.Z, stay] <;> ring

theorem populations (γ t : ℝ≥0) (ρ : MState (Fin 2)) (i : Fin 2) :
    (channel γ t ρ).m i i = ρ.m i i := by
  change (channel γ t).map ρ.m i i = _
  rw [channel_apply]
  simp [matrix]

theorem coherence (γ t : ℝ≥0) (ρ : MState (Fin 2)) :
    (channel γ t ρ).m 0 1 = (Real.exp (-(γ : ℝ) * (t : ℝ)) : ℂ) * ρ.m 0 1 := by
  change (channel γ t).map ρ.m 0 1 = _
  rw [channel_apply]
  simp [matrix]

theorem matrix_add (γ t s : ℝ) (ρ : Mat) :
    matrix γ (t + s) ρ = matrix γ t (matrix γ s ρ) := by
  ext i j
  by_cases h : i = j <;> simp [matrix, h, mul_add, Real.exp_add, mul_assoc]

theorem channel_zero (γ : ℝ≥0) : channel γ 0 = CPTPMap.id := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro M
  rw [channel_apply, CPTPMap.id_map]
  ext i j
  simp [matrix]

theorem semigroup (γ t s : ℝ≥0) :
    channel γ (t + s) = (channel γ t).compose (channel γ s) := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro M
  change (channel γ (t + s)).map M = (channel γ t).map ((channel γ s).map M)
  rw [channel_apply, channel_apply, channel_apply, NNReal.coe_add, matrix_add]

/-- The dissipator in the two-dimensional computational basis. -/
def generator (γ : ℝ) (ρ : Mat) : Mat :=
  ((γ : ℂ) / 2) • (Qubit.Z.val * ρ * Qubit.Z.val.conjTranspose - ρ)

theorem generator_apply (γ : ℝ) (ρ : Mat) (i j : Fin 2) :
    generator γ ρ i j = if i = j then 0 else -(γ : ℂ) * ρ i j := by
  simp only [generator, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Qubit.Z] <;> ring

theorem master_equation (γ t : ℝ) (ρ : Mat) (i j : Fin 2) :
    HasDerivAt (fun s => matrix γ s ρ i j) (generator γ (matrix γ t ρ) i j) t := by
  rw [generator_apply]
  by_cases hij : i = j
  · simpa [matrix, hij] using hasDerivAt_const t (ρ i j)
  · have ht : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
      simpa using (hasDerivAt_id' t).const_mul (-γ)
    have hd := ht.exp.ofReal_comp.mul_const (ρ i j)
    simpa [matrix, hij, mul_assoc, mul_left_comm, mul_comm] using hd

/-- Long-time limit of the continuous extension for a strictly positive rate. -/
theorem limit (γ : ℝ) (hγ : 0 < γ) (ρ : Mat) (i j : Fin 2) :
    Tendsto (fun t => matrix γ t ρ i j) atTop
      (𝓝 (if i = j then ρ i j else 0)) := by
  by_cases hij : i = j
  · simp [matrix, hij]
  · have he : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
    have hc := (Complex.continuous_ofReal.tendsto 0).comp he
    simpa [matrix, hij, Function.comp_def] using hc.mul_const (ρ i j)

theorem remote_marginal {A : Type*} [Fintype A] [DecidableEq A] (γ t : ℝ≥0)
    (ρ : MState (A × Fin 2)) :
    (((CPTPMap.id (dIn := A)).prod (channel γ t)) ρ).traceRight = ρ.traceRight :=
  Composite.no_signal_to_left _ _

end QM.Dephasing
