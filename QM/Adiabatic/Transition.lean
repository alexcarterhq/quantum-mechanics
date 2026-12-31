module

public import QM.Adiabatic.Propagator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact difference between instantaneous and transported projections

The difference of the two projections, composed with the propagator, is
an explicit real scalar times a unitary. Its norm and all the ground-band
transition probabilities follow from a single operator identity.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

theorem pauliY_unitary : pauliY ∈ unitary Op := by
  rw [Unitary.mem_iff, isSelfAdjoint_pauliY.star_eq]
  exact ⟨pauliY_sq, pauliY_sq⟩

theorem axis_ground_commutator (x z : ℝ) (v : Space) :
    axis x 0 z (zMinus v) - zMinus (axis x 0 z v) = (I * (x : ℂ)) • pauliY v := by
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis, pauliY, mat_apply, mat_apply]
  fin_cases i <;> simp [mat_apply] <;> ring_nf <;> simp

def signedAmplitude (ω Ω t : ℝ) : ℝ :=
  Real.sin (frequency ω Ω * t / 2) * (-Ω / frequency ω Ω)

theorem effective_commutator (ω Ω t : ℝ) :
    effective ω Ω t * zMinus - zMinus * effective ω Ω t =
      (signedAmplitude ω Ω t : ℂ) • pauliY := by
  apply ContinuousLinearMap.ext
  intro v
  change effective ω Ω t (zMinus v) - zMinus (effective ω Ω t v) =
    (signedAmplitude ω Ω t : ℂ) • pauliY v
  rw [effective, rotation_apply, rotation_apply, map_add, map_smul, map_smul,
    add_sub_add_left_eq_sub, ← smul_sub, effectiveAxis, axis_ground_commutator, smul_smul]
  congr 1
  rw [signedAmplitude, Complex.ofReal_mul]
  apply Complex.ext <;> simp [-Complex.ofReal_sin]

/-- The initial spectral projection evolved by the actual dynamics. -/
def transported (ω Ω t : ℝ) : Op :=
  propagator ω Ω t * ground Ω 0 * star (propagator ω Ω t)

theorem transported_projection {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    IsStarProjection (transported ω Ω t) :=
  conjugate_projection _ (propagator_unitary hw Ω t) _ (ground_projection Ω 0)

theorem transported_intertwines {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    transported ω Ω t * propagator ω Ω t = propagator ω Ω t * ground Ω 0 := by
  rw [transported, mul_assoc, Unitary.star_mul_self_of_mem (propagator_unitary hw Ω t), mul_one]

/-- The operator Pτ − P in the first adiabatic theorem. -/
def projectionError (ω Ω t : ℝ) : Op := transported ω Ω t - ground Ω t

theorem error_times_propagator {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    projectionError ω Ω t * propagator ω Ω t =
      (signedAmplitude ω Ω t : ℂ) • (frame Ω t * pauliY) := by
  rw [projectionError, sub_mul, transported_intertwines hw, ground_zero, propagator, ground,
    ← mul_assoc (frame Ω t * zMinus * star (frame Ω t)), mul_assoc (frame Ω t * zMinus),
    Unitary.star_mul_self_of_mem (frame_unitary Ω t), mul_one, mul_assoc, mul_assoc,
    ← mul_sub, effective_commutator, op_mul_smul]

theorem projection_error_norm {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    ‖projectionError ω Ω t‖ = |signedAmplitude ω Ω t| := by
  rw [← CStarRing.norm_mul_mem_unitary _ (propagator_unitary hw Ω t),
    error_times_propagator hw]
  erw [norm_smul, CStarRing.norm_mem_unitary_mul _ (frame_unitary Ω t),
    CStarRing.norm_of_mem_unitary pauliY_unitary, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem error_norm_on_state {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space) :
    ‖projectionError ω Ω t (propagator ω Ω t v)‖ = |signedAmplitude ω Ω t| * ‖v‖ := by
  change ‖(projectionError ω Ω t * propagator ω Ω t) v‖ = _
  rw [error_times_propagator hw, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  change |signedAmplitude ω Ω t| * ‖frame Ω t (pauliY v)‖ = _
  rw [norm_frame, ContinuousLinearMap.norm_map_of_mem_unitary pauliY_unitary]

/-- Excitation is the actual Born probability for the instantaneous upper eigenspace. -/
def excitation (ω Ω t : ℝ) (v : Space) : ℝ :=
  prob (excited Ω t) (propagator ω Ω t v)

theorem excitation_eq_error_sq {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space)
    (hv : ground Ω 0 v = v) (hn : ‖v‖ = 1) :
    excitation ω Ω t v = ‖projectionError ω Ω t‖ ^ 2 := by
  have he : transported ω Ω t (propagator ω Ω t v) = propagator ω Ω t v := by
    change (transported ω Ω t * propagator ω Ω t) v = _
    rw [transported_intertwines hw]
    exact congrArg (propagator ω Ω t) hv
  have h : excited Ω t (propagator ω Ω t v) =
      projectionError ω Ω t (propagator ω Ω t v) := by
    change propagator ω Ω t v - ground Ω t (propagator ω Ω t v) =
      transported ω Ω t (propagator ω Ω t v) - ground Ω t (propagator ω Ω t v)
    rw [he]
  rw [excitation, prob, h, error_norm_on_state hw, hn, mul_one, projection_error_norm hw]

theorem excitation_exact {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space)
    (hv : ground Ω 0 v = v) (hn : ‖v‖ = 1) :
    excitation ω Ω t v =
      (Ω / frequency ω Ω) ^ 2 * Real.sin (frequency ω Ω * t / 2) ^ 2 := by
  rw [excitation_eq_error_sq hw Ω t v hv hn, projection_error_norm hw, sq_abs,
    signedAmplitude, mul_pow, neg_div, neg_sq, mul_comm]

theorem excitation_down {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    excitation ω Ω t down =
      (Ω / frequency ω Ω) ^ 2 * Real.sin (frequency ω Ω * t / 2) ^ 2 :=
  excitation_exact hw Ω t down (by simp) norm_down

end QM.Adiabatic
end
