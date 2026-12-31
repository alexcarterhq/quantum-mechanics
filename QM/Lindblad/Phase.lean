module

public import QM.Lindblad.Modes
public import QM.Dephasing
import Mathlib.Tactic.Module

/-! # Identification of the random Pauli-Z channel and the exponential semigroup -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

namespace Phase

variable (h : Hbar) (γ : ℝ≥0)

def model : Model (Fin 2) Unit where
  hbar := h
  H := 0
  hermitian := Matrix.isHermitian_zero
  jump _ := (Real.sqrt ((γ : ℝ)/2) : ℂ) • Qubit.Z.val

theorem generator (X : Mat (Fin 2)) :
    (model h γ).generator X = Dephasing.generator γ X := by
  have hs : (Real.sqrt ((γ : ℝ)/2) : ℂ)^2 = (γ : ℂ) / 2 := by
    rw [← Complex.ofReal_pow]
    refine (congrArg Complex.ofReal (Real.sq_sqrt (div_nonneg γ.val_nonneg zero_le_two))).trans ?_
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    rfl
  have hz : Qubit.Z.valᴴ * Qubit.Z.val = 1 := Qubit.Z.property.1
  rw [Model.generator_eq, Dephasing.generator]
  simp only [model, Fintype.sum_unique, zero_mul, mul_zero, sub_zero, smul_zero,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    mul_smul_comm, hz, one_mul, mul_one, smul_smul, ← pow_two, hs]
  module

def offDiag (X : Mat (Fin 2)) : Mat (Fin 2) :=
  Matrix.of fun i j => if i = j then 0 else X i j

theorem offDiag_mode (X : Mat (Fin 2)) :
    (model h γ).generator (offDiag X) = ((-(γ : ℝ) : ℝ) : ℂ) • offDiag X := by
  rw [generator]
  ext i j
  rw [Dephasing.generator_apply]
  by_cases hij : i = j <;> simp [offDiag, hij]

theorem diagonal_fixed (X : Mat (Fin 2)) (t : ℝ) :
    (model h γ).flow t (X - offDiag X) = X - offDiag X := by
  apply ((model h γ).flow_fixed_iff _).mpr _ t
  rw [generator]
  ext i j
  rw [Dephasing.generator_apply]
  by_cases hij : i = j <;> simp [offDiag, hij]

theorem flow_eq (X : Mat (Fin 2)) (t : ℝ) :
    (model h γ).flow t X = Dephasing.matrix γ t X := by
  conv => lhs; rw [← sub_add_cancel X (offDiag X)]
  rw [map_add, diagonal_fixed, Model.flow_real_mode _ (offDiag_mode h γ X)]
  ext i j
  by_cases hij : i = j <;> simp [offDiag, Dephasing.matrix, hij]

theorem channel_eq (t : ℝ≥0) : (model h γ).channel t = Dephasing.channel γ t := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  rw [Model.channel_apply, flow_eq, Dephasing.channel_apply]

theorem zero_rate (t : ℝ≥0) : (model h 0).channel t = CPTPMap.id := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  rw [Model.channel_apply, flow_eq, CPTPMap.id_map]
  ext i j
  simp [Dephasing.matrix]

theorem stationary_iff (hγ : 0 < γ) (ρ : MState (Fin 2)) :
    (model h γ).Stationary ρ ↔ ∀ i j, i ≠ j → ρ.m i j = 0 := by
  rw [Model.stationary_iff, generator]
  have hn : -(γ : ℂ) ≠ 0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (show (γ : ℝ) ≠ 0 from ne_of_gt hγ))
  constructor
  · intro he i j hne
    have hx := congrArg (fun A : Mat (Fin 2) => A i j) he
    simp only [Dephasing.generator_apply, hne, ite_false, Matrix.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left hn
  intro hz
  ext i j
  rw [Dephasing.generator_apply]
  by_cases hij : i = j
  · simp [hij]
  simp [hij, hz i j hij]

end Phase

end QM.Lindblad
end
