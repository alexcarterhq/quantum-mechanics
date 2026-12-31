module

public import QM.Lindblad.Positive
public import QM.Dynamics
import Mathlib.Tactic.Module

/-!
# The finite-dimensional Lindblad generator

The Hamiltonian has energy units and is time independent. The jump
matrices include the square roots of their rates. The index type of
jumps can be empty. No positivity assumption is made on an input
matrix when deriving the master equation or the trace identity.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

structure Model (d ι : Type*) where
  hbar : Hbar
  H : Mat d
  hermitian : H.IsHermitian
  jump : ι → Mat d

def left {d : Type*} [Fintype d] (A : Mat d) : Super d where
  toFun X := A * X
  map_add' _ _ := mul_add _ _ _
  map_smul' c X := by rw [mul_smul_comm]; rfl
  cont := continuous_const.mul continuous_id

def right {d : Type*} [Fintype d] (A : Mat d) : Super d where
  toFun X := X * A
  map_add' _ _ := add_mul _ _ _
  map_smul' c X := by rw [smul_mul_assoc]; rfl
  cont := continuous_id.mul continuous_const

namespace Model

variable {d ι : Type*} [Fintype d] [Fintype ι] (M : Model d ι)

def loss : Mat d := ∑ i, (M.jump i)ᴴ * M.jump i

def gain : Super d := ∑ i, sandwich (M.jump i)

def drift : Mat d :=
  (-Complex.I / (M.hbar.val : ℂ)) • M.H - (2 : ℂ)⁻¹ • M.loss

def generator : Super d := left M.drift + right M.driftᴴ + M.gain

theorem loss_adjoint : M.lossᴴ = M.loss := by
  simp [loss, Matrix.conjTranspose_sum]

theorem gain_apply (X : Mat d) :
    M.gain X = ∑ i, M.jump i * X * (M.jump i)ᴴ := by
  rw [gain, _root_.sum_apply]
  simp only [sandwich_apply]

theorem drift_adjoint :
    M.driftᴴ = -(-Complex.I / (M.hbar.val : ℂ)) • M.H - (2 : ℂ)⁻¹ • M.loss := by
  rw [drift, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    M.hermitian.eq, M.loss_adjoint]
  simp [neg_div]

theorem drift_sum : M.drift + M.driftᴴ = -M.loss := by
  rw [M.drift_adjoint, drift]
  module

theorem generator_apply (X : Mat d) :
    M.generator X = M.drift * X + X * M.driftᴴ + M.gain X := by
  rw [generator, add_apply, add_apply]
  rfl

theorem generator_eq (X : Mat d) :
    M.generator X =
      (-Complex.I / (M.hbar.val : ℂ)) • (M.H * X - X * M.H) +
       ∑ i, (M.jump i * X * (M.jump i)ᴴ -
         (2 : ℂ)⁻¹ • ((M.jump i)ᴴ * M.jump i * X + X * ((M.jump i)ᴴ * M.jump i))) := by
  rw [generator_apply, drift_adjoint, drift, sub_mul, mul_sub, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, gain_apply,
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, loss]
  module

theorem gain_trace (X : Mat d) : (M.gain X).trace = (M.loss * X).trace := by
  rw [gain_apply, loss, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _

theorem generator_trace (X : Mat d) : (M.generator X).trace = 0 := by
  rw [generator_apply, Matrix.trace_add, Matrix.trace_add, gain_trace,
    Matrix.trace_mul_comm X M.driftᴴ, ← Matrix.trace_add, ← add_mul, drift_sum,
    neg_mul, Matrix.trace_neg, neg_add_cancel]

variable [DecidableEq d]

theorem gain_cp : CP M.gain := cp_sum (fun i => cp_sandwich (M.jump i))

end Model

end QM.Lindblad
end
