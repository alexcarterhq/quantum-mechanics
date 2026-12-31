module

public import QM.Adiabatic.Frame
public import QM.Adiabatic.Evolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact dynamics in the rotating frame

In that frame the constant Hamiltonian is ħ(ω Z − Ω X)/2. Undoing the
change of coordinates cancels the −Ω X term in the derivative.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

def frequency (ω Ω : ℝ) : ℝ := Real.sqrt (Ω ^ 2 + ω ^ 2)

theorem frequency_sq (ω Ω : ℝ) : frequency ω Ω ^ 2 = Ω ^ 2 + ω ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem frequency_pos {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) : 0 < frequency ω Ω :=
  Real.sqrt_pos.mpr (by positivity)

theorem frequency_ge (ω Ω : ℝ) : ω ≤ frequency ω Ω := by
  rw [frequency]
  exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg Ω))))

def effectiveAxis (ω Ω : ℝ) : Op := axis (-Ω / frequency ω Ω) 0 (ω / frequency ω Ω)

theorem effective_unit {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    (-Ω / frequency ω Ω) ^ 2 + (0 : ℝ) ^ 2 + (ω / frequency ω Ω) ^ 2 = 1 := by
  rw [div_pow, div_pow, neg_sq, zero_pow (by decide : 2 ≠ 0), add_zero,
    ← add_div, ← frequency_sq, div_self (pow_ne_zero 2 (frequency_pos hw Ω).ne')]

theorem effective_square {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    effectiveAxis ω Ω * effectiveAxis ω Ω = 1 :=
  axis_sq (effective_unit hw Ω)

def effective (ω Ω t : ℝ) : Op := rotation (effectiveAxis ω Ω) (frequency ω Ω * t)

/-- Evolution from time zero back in the laboratory frame. -/
def propagator (ω Ω t : ℝ) : Op := frame Ω t * effective ω Ω t

@[simp] theorem propagator_zero (ω Ω : ℝ) : propagator ω Ω 0 = 1 := by
  simp [propagator, effective]

theorem effective_unitary {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    effective ω Ω t ∈ unitary Op :=
  axis_rotation_mem_unitary (effective_unit hw Ω) _

theorem propagator_unitary {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    propagator ω Ω t ∈ unitary Op :=
  (unitary Op).mul_mem (frame_unitary Ω t) (effective_unitary hw Ω t)

theorem norm_propagator {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space) :
    ‖propagator ω Ω t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (propagator_unitary hw Ω t) v

theorem effective_sum (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) :
    (energy h Ω : ℂ) • pauliX +
      (energy h (frequency ω Ω) : ℂ) • effectiveAxis ω Ω = (energy h ω : ℂ) • pauliZ := by
  have hn := (frequency_pos hw Ω).ne'
  have h₁ : energy h (frequency ω Ω) * (-Ω / frequency ω Ω) = -energy h Ω := by
    unfold energy
    field_simp
  have h₂ : energy h (frequency ω Ω) * (ω / frequency ω Ω) = energy h ω := by
    unfold energy
    field_simp
  erw [effectiveAxis, axis_eq, Complex.ofReal_zero, zero_smul ℂ pauliY, add_zero, smul_add,
    smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h₁, h₂,
    Complex.ofReal_neg, ← add_assoc, ← add_smul (energy h Ω : ℂ) _ pauliX,
    add_neg_cancel, zero_smul ℂ pauliX, zero_add]

theorem frame_cancellation (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    ((energy h Ω : ℂ) • pauliX) * frame Ω t +
      frame Ω t * ((energy h (frequency ω Ω) : ℂ) • effectiveAxis ω Ω) =
      hamiltonian h ω Ω t * frame Ω t := by
  rw [op_smul_mul, pauliX_comm_frame, ← op_mul_smul, ← mul_add, effective_sum h hw,
    hamiltonian, op_smul_mul, direction_frame, op_mul_smul]

/-- Operator-norm differentiability of the full propagator. -/
theorem propagator_hasDerivAt (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    HasDerivAt (propagator ω Ω)
      (Bounded.generator h (hamiltonian h ω Ω t) * propagator ω Ω t) t := by
  have hd := (hasDerivAt_rotation pauliX_sq h.val Ω t h.property).mul
    (hasDerivAt_rotation (effective_square hw Ω) h.val (frequency ω Ω) t h.property)
  refine hd.congr_deriv ?_
  change ((-I / (h.val : ℂ)) • (((energy h Ω : ℂ) • pauliX) * frame Ω t)) *
        effective ω Ω t + frame Ω t * ((-I / (h.val : ℂ)) •
          (((energy h (frequency ω Ω) : ℂ) • effectiveAxis ω Ω) * effective ω Ω t)) = _
  erw [op_smul_mul, op_mul_smul, ← smul_add (-I / (h.val : ℂ))]
  rw [← mul_assoc (frame Ω t), ← add_mul, frame_cancellation h hw, mul_assoc,
    Bounded.generator, op_smul_mul (-I / (h.val : ℂ)) (hamiltonian h ω Ω t), propagator]

theorem propagator_solves (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) (v : Space) :
    IsSolution h (hamiltonian h ω Ω) (fun t => propagator ω Ω t v) := by
  intro t
  let ev := (ContinuousLinearMap.apply ℂ Space v).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt t (propagator_hasDerivAt h hw Ω t)

theorem schrodinger (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space) :
    (I * (h.val : ℂ)) • deriv (fun u => propagator ω Ω u v) t =
      hamiltonian h ω Ω t (propagator ω Ω t v) :=
  (propagator_solves h hw Ω v).schrodinger t

theorem unique_solution (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) (v : Space)
    {ψ : ℝ → Space} (hψ : IsSolution h (hamiltonian h ω Ω) ψ) (h₀ : ψ 0 = v) :
    ψ = fun t => propagator ω Ω t v :=
  hψ.unique (propagator_solves h hw Ω v) (hamiltonian_selfAdjoint h ω Ω) 0
    (by rw [h₀, propagator_zero]; rfl)

theorem existsUnique_solution (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω : ℝ) (v : Space) :
    ∃! ψ : ℝ → Space, IsSolution h (hamiltonian h ω Ω) ψ ∧ ψ 0 = v :=
  ⟨_, ⟨propagator_solves h hw Ω v, by rw [propagator_zero]; rfl⟩,
    fun _ hψ => unique_solution h hw Ω v hψ.1 hψ.2⟩

end QM.Adiabatic
end
