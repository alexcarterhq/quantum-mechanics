module

public import QM.Adiabatic.Scaled
public import QM.Projection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Born probabilities and final energy

The probability of ending outside the initial band agrees with the
instantaneous projection expectation. Interchanging the two initial
bands gives the same transition probability.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open scoped InnerProductSpace

theorem transition_expectation (ω θ τ s : ℝ) (v : Space) :
    ⟪scaled ω θ τ s v, (1 - ground θ s : Op) (scaled ω θ τ s v)⟫_ℂ =
      (transition ω θ τ s v : ℂ) :=
  Projective.expectation (excited_projection θ s) _

theorem transition_probability {ω : ℝ} (hw : 0 < ω) (θ τ s : ℝ) (v : Space)
    (hn : ‖v‖ = 1) : 0 ≤ transition ω θ τ s v ∧ transition ω θ τ s v ≤ 1 :=
  Projective.probability (excited_projection θ s)
    ((norm_propagator hw (θ / τ) (τ * s) v).trans hn)

theorem ground_probability {ω : ℝ} (hw : 0 < ω) (θ τ s : ℝ) (v : Space) (hn : ‖v‖ = 1) :
    prob (ground θ s) (scaled ω θ τ s v) = 1 - transition ω θ τ s v := by
  have h := Projective.weight_add_complement (ground_projection θ s) (scaled ω θ τ s v)
  have hu : ‖scaled ω θ τ s v‖ = 1 := (norm_propagator hw _ _ _).trans hn
  rw [hu, one_pow] at h
  exact eq_sub_of_add_eq h

theorem ground_tracking {ω : ℝ} (hw : 0 < ω) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    1 - (θ / ω) ^ 2 * (1 / τ ^ 2) ≤ prob (ground θ s) (scaled ω θ τ s v) := by
  rw [ground_probability hw θ τ s v hn]
  exact sub_le_sub_left (runtime_excitation_bound hw θ hτ s v hv hn) _

theorem reverse_transition {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space)
    (hv : excited Ω 0 v = v) (hn : ‖v‖ = 1) :
    prob (ground Ω t) (propagator ω Ω t v) = ‖projectionError ω Ω t‖ ^ 2 := by
  change v - ground Ω 0 v = v at hv
  rw [sub_eq_self] at hv
  have he : transported ω Ω t (propagator ω Ω t v) = 0 := by
    change (transported ω Ω t * propagator ω Ω t) v = _
    rw [transported_intertwines hw]
    change propagator ω Ω t (ground Ω 0 v) = 0
    rw [hv, map_zero]
  have h := error_norm_on_state hw Ω t v
  rw [projectionError, sub_apply, he, zero_sub, norm_neg, hn, mul_one] at h
  rw [prob, h, projection_error_norm hw]

theorem reverse_transition_exact {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (v : Space)
    (hv : excited Ω 0 v = v) (hn : ‖v‖ = 1) :
    prob (ground Ω t) (propagator ω Ω t v) =
      (Ω / frequency ω Ω) ^ 2 * Real.sin (frequency ω Ω * t / 2) ^ 2 := by
  rw [reverse_transition hw Ω t v hv hn, ← excitation_eq_error_sq hw Ω t down (by simp) norm_down,
    excitation_down hw]

/-- Actual expectation of the instantaneous energy, expressed through the two Born weights. -/
theorem energy_expectation (h : Hbar) {ω : ℝ} (hw : 0 < ω) (θ τ s : ℝ)
    (v : Space) (hn : ‖v‖ = 1) :
    ⟪scaled ω θ τ s v, hamiltonian h ω θ s (scaled ω θ τ s v)⟫_ℂ =
      ((energy h ω * (2 * transition ω θ τ s v - 1) : ℝ) : ℂ) := by
  let w := scaled ω θ τ s v
  have hu : ‖w‖ = 1 := (norm_propagator hw _ _ _).trans hn
  have hg : ⟪w, ground θ s w⟫_ℂ = ((1 - transition ω θ τ s v : ℝ) : ℂ) :=
    (Projective.expectation (ground_projection θ s) w).trans
      (congrArg Complex.ofReal (ground_probability hw θ τ s v hn))
  have he : direction θ s w = w - (2 : ℂ) • ground θ s w := by
    rw [ground_formula, smul_apply, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    change direction θ s w = w - (w - direction θ s w)
    rw [sub_sub_cancel]
  change ⟪w, hamiltonian h ω θ s w⟫_ℂ = _
  rw [hamiltonian, smul_apply, inner_smul_right, he, inner_sub_right, inner_smul_right,
    hg, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

end QM.Adiabatic
end
