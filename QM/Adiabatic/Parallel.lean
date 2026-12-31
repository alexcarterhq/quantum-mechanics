module

public import QM.Adiabatic.Connection
public import QM.Adiabatic.Path
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Kato transport along a great circle

The rotating frame has no component of the velocity inside either energy
subspace. Its generator is precisely the commutator of the derivative of
the ground projection with that projection.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)
open scoped InnerProductSpace

def parallelGenerator (Ω : ℝ) : Op := (-I * ((Ω / 2 : ℝ) : ℂ)) • pauliX

theorem frame_hasDerivAt (Ω t : ℝ) :
    HasDerivAt (frame Ω) (parallelGenerator Ω * frame Ω t) t := by
  refine (hasDerivAt_rotation pauliX_sq 1 Ω t zero_lt_one).congr_deriv ?_
  erw [Complex.ofReal_one, div_one, one_mul Ω, op_smul_mul, smul_smul,
    parallelGenerator, op_smul_mul]
  rfl

theorem frame_intertwines (Ω t : ℝ) :
    ground Ω t * frame Ω t = frame Ω t * zMinus := by
  rw [ground, mul_assoc, Unitary.star_mul_self_of_mem (frame_unitary Ω t), mul_one]

theorem frame_cancel {Ω t : ℝ} {A B : Op}
    (h : A * frame Ω t = B * frame Ω t) : A = B := by
  have hu := congrArg (· * star (frame Ω t)) h
  rwa [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (frame_unitary Ω t),
    mul_one, mul_one] at hu

theorem ground_derivative (Ω t : ℝ) :
    deriv (ground Ω) t = parallelGenerator Ω * ground Ω t - ground Ω t * parallelGenerator Ω := by
  have hd : Differentiable ℝ (ground Ω) :=
    (ground_contDiff Ω 1).differentiable (by norm_num)
  have hf := frame_hasDerivAt Ω t
  have hx := (hd t).hasDerivAt.mul hf
  rw [show ground Ω * frame Ω = (fun u => frame Ω u * zMinus) from
    funext (frame_intertwines Ω)] at hx
  have he := hx.unique (hf.mul_const zMinus)
  apply eq_sub_of_add_eq
  apply frame_cancel (Ω := Ω) (t := t)
  rwa [add_mul, mul_assoc (ground Ω t), mul_assoc (parallelGenerator Ω),
    frame_intertwines, ← mul_assoc (parallelGenerator Ω)]

theorem pauliX_off_diagonal : pauliX * zMinus + zMinus * pauliX = pauliX := by
  apply ContinuousLinearMap.ext
  intro v
  change pauliX (zMinus v) + zMinus (pauliX v) = pauliX v
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [pauliX, mat_apply]

theorem pauliX_off_diagonal_ground (Ω t : ℝ) :
    pauliX * ground Ω t + ground Ω t * pauliX = pauliX := by
  apply frame_cancel (Ω := Ω) (t := t)
  rw [add_mul, mul_assoc, frame_intertwines, ← mul_assoc, pauliX_comm_frame,
    mul_assoc (ground Ω t), pauliX_comm_frame, ← mul_assoc (ground Ω t),
    frame_intertwines, mul_assoc, mul_assoc, ← mul_add, pauliX_off_diagonal]

theorem parallelGenerator_off_diagonal (Ω t : ℝ) :
    parallelGenerator Ω * ground Ω t + ground Ω t * parallelGenerator Ω =
      parallelGenerator Ω := by
  erw [parallelGenerator, op_smul_mul, op_mul_smul, ← smul_add,
    pauliX_off_diagonal_ground]

theorem connection_ground (Ω t : ℝ) : connection (ground Ω) t = parallelGenerator Ω :=
  connection_unique (ground_projection Ω t).isIdempotentElem.eq
    (parallelGenerator_off_diagonal Ω t) (ground_derivative Ω t)

/-- The operator equation for Kato's parallel transport. -/
theorem parallel_hasDerivAt (Ω t : ℝ) :
    HasDerivAt (frame Ω) (connection (ground Ω) t * frame Ω t) t := by
  rw [connection_ground]
  exact frame_hasDerivAt Ω t

theorem parallel_derivative (Ω t : ℝ) (v : Space) :
    HasDerivAt (fun u => frame Ω u v) (connection (ground Ω) t (frame Ω t v)) t :=
  ((ContinuousLinearMap.apply ℂ Space v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (parallel_hasDerivAt Ω t)

theorem parallel_ground (Ω t : ℝ) (v : Space) (hv : ground Ω 0 v = v) :
    ground Ω t (frame Ω t v) = frame Ω t v := by
  change (ground Ω t * frame Ω t) v = _
  rw [frame_intertwines, ← ground_zero Ω]
  exact congrArg (frame Ω t) hv

theorem parallel_orthogonal (Ω t : ℝ) (v : Space) (hv : ground Ω 0 v = v) :
    ground Ω t (deriv (fun u => frame Ω u v) t) = 0 := by
  rw [(parallel_derivative Ω t v).deriv, connection_ground]
  rw [← parallel_ground Ω t v hv]
  change (ground Ω t * parallelGenerator Ω * ground Ω t) (frame Ω t v) = 0
  rw [sandwich_zero (ground_projection Ω t).isIdempotentElem.eq
    (parallelGenerator_off_diagonal Ω t)]
  rfl

theorem parallel_inner_zero (Ω t : ℝ) (v : Space) (hv : ground Ω 0 v = v) :
    ⟪frame Ω t v, deriv (fun u => frame Ω u v) t⟫_ℂ = 0 := by
  have h := ContinuousLinearMap.adjoint_inner_right (ground Ω t) (frame Ω t v)
    (deriv (fun u => frame Ω u v) t)
  rw [← ContinuousLinearMap.star_eq_adjoint, (ground_projection Ω t).isSelfAdjoint.star_eq,
    parallel_ground Ω t v hv, parallel_orthogonal Ω t v hv, inner_zero_right] at h
  exact h.symm

end QM.Adiabatic
end
