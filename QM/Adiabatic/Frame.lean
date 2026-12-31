module

public import QM.Spin.Rotation
public import QM.Dynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A spin in a uniformly rotating magnetic field

The field starts on the positive z axis and rotates about the x axis at
angular velocity Ω. For ω > 0 the instantaneous ground state begins at
spin down. Energies have units fixed by the positive parameter h.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

def frame (Ω t : ℝ) : Op := rotation pauliX (Ω * t)

theorem frame_unitary (Ω t : ℝ) : frame Ω t ∈ unitary Op :=
  rotation_mem_unitary isSelfAdjoint_pauliX pauliX_sq _

@[simp] theorem frame_zero (Ω : ℝ) : frame Ω 0 = 1 := by simp [frame]

@[simp] theorem norm_frame (Ω t : ℝ) (v : Space) : ‖frame Ω t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (frame_unitary Ω t) _

theorem op_smul_mul (z : ℂ) (A B : Op) : (z • A) * B = z • (A * B) := rfl

theorem op_mul_smul (z : ℂ) (A B : Op) : A * (z • B) = z • (A * B) := by
  apply ContinuousLinearMap.ext
  intro v
  exact map_smul A z (B v)

theorem pauliX_comm_frame (Ω t : ℝ) : pauliX * frame Ω t = frame Ω t * pauliX := by
  simp only [frame, rotation, mul_add, add_mul, op_smul_mul, op_mul_smul,
    mul_one, one_mul]

theorem conjugate_mul (U : Op) (hU : U ∈ unitary Op) (A B : Op) :
    U * A * star U * (U * B * star U) = U * (A * B) * star U := by
  rw [mul_assoc (U * A), ← mul_assoc (star U), ← mul_assoc (star U) U,
    Unitary.star_mul_self_of_mem hU, one_mul, ← mul_assoc, mul_assoc U]

theorem conjugate_projection (U : Op) (hU : U ∈ unitary Op) (P : Op)
    (hP : IsStarProjection P) : IsStarProjection (U * P * star U) := by
  rw [isStarProjection_iff', conjugate_mul U hU, hP.isIdempotentElem.eq, star_mul,
    star_star, star_mul, hP.isSelfAdjoint.star_eq, mul_assoc]
  exact ⟨rfl, rfl⟩

def direction (Ω t : ℝ) : Op := frame Ω t * pauliZ * star (frame Ω t)

def energy (h : Hbar) (ω : ℝ) : ℝ := h.val * ω / 2

def hamiltonian (h : Hbar) (ω Ω t : ℝ) : Op := (energy h ω : ℂ) • direction Ω t

def ground (Ω t : ℝ) : Op := frame Ω t * zMinus * star (frame Ω t)

def excited (Ω t : ℝ) : Op := 1 - ground Ω t

theorem direction_selfAdjoint (Ω t : ℝ) : IsSelfAdjoint (direction Ω t) := by
  rw [isSelfAdjoint_iff, direction, star_mul, star_star, star_mul,
    isSelfAdjoint_pauliZ.star_eq, mul_assoc]

theorem direction_square (Ω t : ℝ) : direction Ω t * direction Ω t = 1 := by
  rw [direction, conjugate_mul _ (frame_unitary Ω t), pauliZ_sq, mul_one,
    Unitary.mul_star_self_of_mem (frame_unitary Ω t)]

theorem direction_frame (Ω t : ℝ) :
    direction Ω t * frame Ω t = frame Ω t * pauliZ := by
  rw [direction, mul_assoc, Unitary.star_mul_self_of_mem (frame_unitary Ω t), mul_one]

theorem hamiltonian_selfAdjoint (h : Hbar) (ω Ω t : ℝ) :
    IsSelfAdjoint (hamiltonian h ω Ω t) := by
  rw [isSelfAdjoint_iff, hamiltonian, star_smul, (direction_selfAdjoint Ω t).star_eq]
  simp

theorem hamiltonian_square (h : Hbar) (ω Ω t : ℝ) :
    hamiltonian h ω Ω t * hamiltonian h ω Ω t =
      (energy h ω : ℂ) ^ 2 • (1 : Op) := by
  rw [hamiltonian, op_smul_mul, op_mul_smul, smul_smul, direction_square, sq]

theorem energy_pos (h : Hbar) {ω : ℝ} (hw : 0 < ω) : 0 < energy h ω :=
  div_pos (mul_pos h.property hw) zero_lt_two

theorem ground_projection (Ω t : ℝ) : IsStarProjection (ground Ω t) :=
  conjugate_projection _ (frame_unitary Ω t) _ isStarProjection_zMinus

theorem excited_projection (Ω t : ℝ) : IsStarProjection (excited Ω t) :=
  (ground_projection Ω t).one_sub

@[simp] theorem ground_zero (Ω : ℝ) : ground Ω 0 = zMinus := by simp [ground]

theorem ground_formula (Ω t : ℝ) :
    ground Ω t = (2 : ℂ)⁻¹ • (1 - direction Ω t) := by
  rw [ground, zMinus, op_mul_smul, op_smul_mul, mul_sub, mul_one,
    sub_mul, Unitary.mul_star_self_of_mem (frame_unitary Ω t), direction]

theorem ground_fixed_iff (Ω t : ℝ) (v : Space) :
    ground Ω t v = v ↔ direction Ω t v = -v := by
  rw [ground_formula]
  change (2 : ℂ)⁻¹ • (v - direction Ω t v) = v ↔ _
  rw [inv_smul_eq_iff₀ (two_ne_zero : (2 : ℂ) ≠ 0), two_smul, sub_eq_add_neg,
    add_right_inj, neg_eq_iff_eq_neg]

theorem excited_fixed_iff (Ω t : ℝ) (v : Space) :
    excited Ω t v = v ↔ direction Ω t v = v := by
  rw [excited, ground_formula]
  change v - (2 : ℂ)⁻¹ • (v - direction Ω t v) = v ↔ _
  rw [sub_eq_self, smul_eq_zero, sub_eq_zero]
  simp [eq_comm]

theorem ground_eigenspace (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space) :
    ground Ω t v = v ↔ hamiltonian h ω Ω t v = -(energy h ω : ℂ) • v := by
  rw [ground_fixed_iff, hamiltonian, smul_apply, neg_smul, ← smul_neg,
    smul_right_inj (Complex.ofReal_ne_zero.mpr (energy_pos h hw).ne')]

theorem excited_eigenspace (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space) :
    excited Ω t v = v ↔ hamiltonian h ω Ω t v = (energy h ω : ℂ) • v := by
  rw [excited_fixed_iff, hamiltonian, smul_apply,
    smul_right_inj (Complex.ofReal_ne_zero.mpr (energy_pos h hw).ne')]

@[simp] theorem norm_down : ‖down‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, down]

@[simp] theorem down_fixed : zMinus down = down := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [down]

theorem moving_ground (Ω t : ℝ) : ground Ω t (frame Ω t down) = frame Ω t down := by
  change (ground Ω t * frame Ω t) down = _
  rw [ground, mul_assoc, Unitary.star_mul_self_of_mem (frame_unitary Ω t), mul_one]
  change frame Ω t (zMinus down) = _
  rw [down_fixed]

theorem moving_excited (Ω t : ℝ) : excited Ω t (frame Ω t initial) = frame Ω t initial := by
  rw [excited_fixed_iff]
  change (direction Ω t * frame Ω t) initial = _
  rw [direction_frame]
  change frame Ω t (pauliZ initial) = _
  congr 1
  apply PiLp.ext
  intro i
  rw [pauliZ, mat_apply]
  fin_cases i <;> simp [initial]

end QM.Adiabatic
end
