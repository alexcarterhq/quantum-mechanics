module

public import QM.Adiabatic.Parallel
public import QM.Adiabatic.Scaled
import Mathlib.Tactic.Ring

/-!
# Exact counterdiabatic control

Adding iħ[P′,P] supplies the rotation of the eigenbasis. The remaining
Hamiltonian is diagonal in this basis. We exhibit both the control field
and the exact propagator starting at the identity.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

def correction (h : Hbar) (Ω t : ℝ) : Op :=
  (I * (h.val : ℂ)) • connection (ground Ω) t

def assisted (h : Hbar) (ω Ω t : ℝ) : Op :=
  hamiltonian h ω Ω t + correction h Ω t

def assistedPropagator (ω Ω t : ℝ) : Op := frame Ω t * rotation pauliZ (ω * t)

theorem correction_eq (h : Hbar) (Ω t : ℝ) :
    correction h Ω t = (energy h Ω : ℂ) • pauliX := by
  erw [correction, connection_ground, parallelGenerator, smul_smul]
  congr 1
  apply Complex.ext <;> simp [energy]
  ring

theorem correction_selfAdjoint (h : Hbar) (Ω t : ℝ) : IsSelfAdjoint (correction h Ω t) := by
  rw [correction_eq, isSelfAdjoint_iff, star_smul, isSelfAdjoint_pauliX.star_eq]
  simp

theorem assisted_selfAdjoint (h : Hbar) (ω Ω t : ℝ) : IsSelfAdjoint (assisted h ω Ω t) := by
  rw [isSelfAdjoint_iff, assisted, ContinuousLinearMap.star_eq_adjoint, map_add,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    (hamiltonian_selfAdjoint h ω Ω t).star_eq,
    (correction_selfAdjoint h Ω t).star_eq]

theorem correction_scaled (h : Hbar) (θ τ s : ℝ) :
    correction h (θ / τ) (τ * s) =
      (I * (h.val : ℂ) / (τ : ℂ)) • connection (ground θ) s := by
  erw [correction, connection_ground, connection_ground, parallelGenerator, parallelGenerator,
    smul_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem assisted_scaled (h : Hbar) (ω θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    assisted h ω (θ / τ) (τ * s) =
      hamiltonian h ω θ s + (I * (h.val : ℂ) / (τ : ℂ)) • connection (ground θ) s := by
  rw [assisted, hamiltonian_scaled h ω θ hτ, correction_scaled h θ τ]

theorem pauliX_unitary : pauliX ∈ unitary Op := by
  rw [Unitary.mem_iff, isSelfAdjoint_pauliX.star_eq]
  exact ⟨pauliX_sq, pauliX_sq⟩

theorem pauliZ_unitary : pauliZ ∈ unitary Op := by
  rw [Unitary.mem_iff, isSelfAdjoint_pauliZ.star_eq]
  exact ⟨pauliZ_sq, pauliZ_sq⟩

theorem correction_norm (h : Hbar) (Ω t : ℝ) : ‖correction h Ω t‖ = h.val * |Ω| / 2 := by
  erw [correction_eq, norm_smul, CStarRing.norm_of_mem_unitary pauliX_unitary,
    mul_one, Complex.norm_real, Real.norm_eq_abs, energy, abs_div, abs_mul,
    abs_of_pos h.property, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]

@[simp] theorem assistedPropagator_zero (ω Ω : ℝ) : assistedPropagator ω Ω 0 = 1 := by
  simp [assistedPropagator]

theorem assistedPropagator_unitary (ω Ω t : ℝ) : assistedPropagator ω Ω t ∈ unitary Op :=
  (unitary Op).mul_mem (frame_unitary Ω t)
    (rotation_mem_unitary isSelfAdjoint_pauliZ pauliZ_sq _)

theorem assisted_frame (h : Hbar) (ω Ω t : ℝ) :
    ((energy h Ω : ℂ) • pauliX) * frame Ω t +
      frame Ω t * ((energy h ω : ℂ) • pauliZ) = assisted h ω Ω t * frame Ω t := by
  rw [assisted, correction_eq, add_mul, add_comm, hamiltonian,
    op_smul_mul (energy h ω : ℂ), direction_frame, op_mul_smul]

theorem assisted_hasDerivAt (h : Hbar) (ω Ω t : ℝ) :
    HasDerivAt (assistedPropagator ω Ω)
      (Bounded.generator h (assisted h ω Ω t) * assistedPropagator ω Ω t) t := by
  have hd := (hasDerivAt_rotation pauliX_sq h.val Ω t h.property).mul
    (hasDerivAt_rotation pauliZ_sq h.val ω t h.property)
  refine hd.congr_deriv ?_
  change ((-I / (h.val : ℂ)) • (((energy h Ω : ℂ) • pauliX) * frame Ω t)) *
        rotation pauliZ (ω * t) + frame Ω t * ((-I / (h.val : ℂ)) •
          (((energy h ω : ℂ) • pauliZ) * rotation pauliZ (ω * t))) = _
  erw [op_smul_mul, op_mul_smul, ← smul_add (-I / (h.val : ℂ))]
  rw [← mul_assoc (frame Ω t), ← add_mul, assisted_frame, mul_assoc,
    Bounded.generator, op_smul_mul (-I / (h.val : ℂ)) (assisted h ω Ω t), assistedPropagator]

theorem assisted_solves (h : Hbar) (ω Ω : ℝ) (v : Space) :
    IsSolution h (assisted h ω Ω) (fun t => assistedPropagator ω Ω t v) := by
  intro t
  exact ((ContinuousLinearMap.apply ℂ Space v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (assisted_hasDerivAt h ω Ω t)

theorem assisted_unique (h : Hbar) (ω Ω : ℝ) (v : Space) {ψ : ℝ → Space}
    (hψ : IsSolution h (assisted h ω Ω) ψ) (h₀ : ψ 0 = v) :
    ψ = fun t => assistedPropagator ω Ω t v :=
  hψ.unique (assisted_solves h ω Ω v) (assisted_selfAdjoint h ω Ω) 0
    (by rw [h₀, assistedPropagator_zero]; rfl)

theorem rotation_z_commutes (θ : ℝ) :
    rotation pauliZ θ * zMinus = zMinus * rotation pauliZ θ := by
  have hc : pauliZ * zMinus = zMinus * pauliZ := by
    rw [zMinus, op_smul_mul, op_mul_smul, mul_sub, sub_mul, one_mul, mul_one]
  rw [rotation, add_mul, mul_add, op_smul_mul, op_smul_mul, op_mul_smul, op_mul_smul,
    one_mul, mul_one, hc]

theorem assisted_intertwines (ω Ω t : ℝ) :
    assistedPropagator ω Ω t * ground Ω 0 = ground Ω t * assistedPropagator ω Ω t := by
  rw [assistedPropagator, ground_zero, mul_assoc, rotation_z_commutes,
    ← mul_assoc (ground Ω t), frame_intertwines, mul_assoc]

theorem transitionless (ω Ω t : ℝ) (v : Space) (hv : ground Ω 0 v = v) :
    prob (excited Ω t) (assistedPropagator ω Ω t v) = 0 := by
  have he : ground Ω t (assistedPropagator ω Ω t v) = assistedPropagator ω Ω t v := by
    change (ground Ω t * assistedPropagator ω Ω t) v = _
    rw [← assisted_intertwines]
    exact congrArg (assistedPropagator ω Ω t) hv
  change ‖assistedPropagator ω Ω t v - ground Ω t (assistedPropagator ω Ω t v)‖ ^ 2 = 0
  rw [he, sub_self, norm_zero, sq, mul_zero]

end QM.Adiabatic
end
