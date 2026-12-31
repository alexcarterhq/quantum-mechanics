module

public import QM.Adiabatic.Transition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed path and variable runtime

The total signed angle θ is held fixed. Running the path in time τ means
angular speed θ/τ and observing at time τs. This keeps the instantaneous
Hamiltonian at scaled time s independent of τ.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open Complex (I)

theorem projection_bound {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    ‖projectionError ω Ω t‖ ≤ |Ω| / ω := by
  rw [projection_error_norm hw, signedAmplitude, abs_mul, abs_div, abs_neg,
    abs_of_pos (frequency_pos hw Ω)]
  exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg Ω) (frequency_pos hw Ω).le)
    (Real.abs_sin_le_one _)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hw (frequency_ge ω Ω))

theorem excitation_bound {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space)
    (hv : ground Ω 0 v = v) (hn : ‖v‖ = 1) :
    excitation ω Ω t v ≤ Ω ^ 2 / ω ^ 2 := by
  rw [excitation_eq_error_sq hw Ω t v hv hn, ← sq_abs Ω, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (projection_bound hw Ω t) 2

theorem frame_scaled (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    frame (θ / τ) (τ * s) = frame θ s := by
  rw [frame, ← mul_assoc, div_mul_cancel₀ _ hτ.ne', frame]

theorem hamiltonian_scaled (h : Hbar) (ω θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    hamiltonian h ω (θ / τ) (τ * s) = hamiltonian h ω θ s := by
  rw [hamiltonian, direction, frame_scaled θ hτ, hamiltonian, direction]

theorem ground_scaled (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    ground (θ / τ) (τ * s) = ground θ s := by
  rw [ground, frame_scaled θ hτ, ground]

def scaled (ω θ τ s : ℝ) : Op := propagator ω (θ / τ) (τ * s)

@[simp] theorem scaled_zero (ω θ τ : ℝ) : scaled ω θ τ 0 = 1 := by simp [scaled]

theorem scaled_unitary {ω : ℝ} (hw : 0 < ω) (θ τ s : ℝ) :
    scaled ω θ τ s ∈ unitary Op := propagator_unitary hw _ _

/-- Equation with respect to scaled time s, with the runtime factor explicit. -/
theorem scaled_hasDerivAt (h : Hbar) {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) (v : Space) :
    HasDerivAt (fun u => scaled ω θ τ u v)
      (τ • Bounded.generator h (hamiltonian h ω θ s) (scaled ω θ τ s v)) s := by
  have hd := (propagator_solves h hw (θ / τ) v (τ * s)).scomp s
    ((hasDerivAt_id' s).const_mul τ)
  rw [mul_one, hamiltonian_scaled h ω θ hτ] at hd
  exact hd

theorem scaled_schrodinger (h : Hbar) {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) (v : Space) :
    (I * (h.val : ℂ)) • deriv (fun u => scaled ω θ τ u v) s =
      τ • hamiltonian h ω θ s (scaled ω θ τ s v) := by
  have hn := Complex.ofReal_ne_zero.mpr h.property.ne'
  have hi : I * (h.val : ℂ) * (-I / (h.val : ℂ)) = 1 := by
    field_simp
    simp
  rw [(scaled_hasDerivAt h hw θ hτ s v).deriv, smul_comm (I * (h.val : ℂ)) τ,
    Bounded.generator, smul_apply, smul_smul, hi, one_smul]

def scaledError (ω θ τ s : ℝ) : Op :=
  scaled ω θ τ s * ground θ 0 * star (scaled ω θ τ s) - ground θ s

def transition (ω θ τ s : ℝ) (v : Space) : ℝ :=
  prob (excited θ s) (scaled ω θ τ s v)

theorem scaledError_eq (ω θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    scaledError ω θ τ s = projectionError ω (θ / τ) (τ * s) := by
  rw [scaledError, scaled, projectionError, transported, ground_scaled θ hτ,
    ground_zero, ground_zero]

theorem transition_eq (ω θ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (v : Space) :
    transition ω θ τ s v = excitation ω (θ / τ) (τ * s) v := by
  rw [transition, scaled, excitation, excited, excited, ground_scaled θ hτ]

theorem transition_eq_error_sq {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (s : ℝ) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    transition ω θ τ s v = ‖scaledError ω θ τ s‖ ^ 2 := by
  rw [transition_eq ω θ hτ, scaledError_eq ω θ hτ]
  exact excitation_eq_error_sq hw _ _ v (by simpa using hv) hn

theorem runtime_projection_bound {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (s : ℝ) :
    ‖scaledError ω θ τ s‖ ≤ |θ| / ω * (1 / τ) := by
  rw [scaledError_eq ω θ hτ]
  refine (projection_bound hw _ _).trans_eq ?_
  rw [abs_div, abs_of_pos hτ]
  ring

theorem runtime_excitation_bound {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (s : ℝ) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    transition ω θ τ s v ≤ (θ / ω) ^ 2 * (1 / τ ^ 2) := by
  rw [transition_eq_error_sq hw θ hτ s v hv hn]
  refine (pow_le_pow_left₀ (norm_nonneg _) (runtime_projection_bound hw θ hτ s) 2).trans_eq ?_
  rw [mul_pow, div_pow, sq_abs, div_pow, one_pow, div_pow]

end QM.Adiabatic
end
