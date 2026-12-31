module

public import QM.Hubbard.DimerResidual
public import QM.Perturbation
import Mathlib.Tactic.Positivity

/-!
# A dynamical error bound for the antiferromagnetic spin approximation

The admixture of charge states gives an error bounded uniformly in
time at the exact exchange coefficient. Substituting 4t²/U adds a
phase error bounded by the exchange remainder and elapsed time.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (gap)

theorem highPart_bound (t : ℝ) {U : ℝ} (hu : 0 < U) :
    ‖highPart t U‖ ≤ 2 * |t| / U := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [highPart_norm_sq, div_pow, mul_pow, sq_abs]
  norm_num
  exact ground_pair_bound t hu

theorem matched_bound (h : Hbar) (t s : ℝ) {U : ℝ} (hu : 0 < U) (v : Bell.Space) :
    ‖Bounded.evolve h (H t U) s (register v) -
      Bounded.evolve h (effective (exchange t U)) s (register v)‖ ≤
        4 * |t| / U * ‖v‖ := by
  have hg : 0 < gap t U := by rw [gap_split]; linarith [exchange_nonneg t U]
  have hp : ‖Spectral.phase h (U + exchange t U) s - Spectral.phase h (-exchange t U) s‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Spectral.phase_norm, Spectral.phase_norm]
    norm_num
  rw [matched_error h t U s hg.ne', norm_smul, norm_smul]
  calc
    _ ≤ ‖v‖ * (2 * (2 * |t| / U)) :=
      mul_le_mul (overlap_norm v)
        (mul_le_mul hp (highPart_bound t hu) (norm_nonneg _) (by norm_num))
        (by positivity) (norm_nonneg _)
    _ = _ := by ring

theorem exchange_phase_bound (h : Hbar) (t s : ℝ) {U : ℝ} (hu : 0 < U) (v : Bell.Space) :
    ‖Bounded.evolve h (effective (exchange t U)) s (register v) -
      Bounded.evolve h (effective (4*t^2/U)) s (register v)‖ ≤
        16*t^4/U^3 / h.val * |s| * ‖v‖ := by
  have he := exchange_approximation t hu
  refine (Perturbation.state_bound h _ _ (effective_hermitian _) (effective_hermitian _)
    s (register v)).trans ?_
  rw [effective_distance, abs_sub_comm, abs_of_nonneg he.1, register_norm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he.2 h.property.le) (abs_nonneg _))
    (norm_nonneg _)

theorem spin_approximation (h : Hbar) (t s : ℝ) {U : ℝ} (hu : 0 < U) (v : Bell.Space) :
    ‖Bounded.evolve h (H t U) s (register v) -
      Bounded.evolve h (effective (4*t^2/U)) s (register v)‖ ≤
        (4 * |t| / U + 16*t^4/U^3 * |s| / h.val) * ‖v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Bounded.evolve h (effective (exchange t U))
    s (register v)) _).trans ?_
  refine (add_le_add (matched_bound h t s hu v) (exchange_phase_bound h t s hu v)).trans_eq ?_
  ring

/-- Control on a whole exchange time scale, including negative times. -/
theorem spin_approximation_window (h : Hbar) {t U s C : ℝ} (ht : t ≠ 0) (hu : 0 < U)
    (hs : |s| ≤ C * h.val * U / (4*t^2)) (v : Bell.Space) :
    ‖Bounded.evolve h (H t U) s (register v) -
      Bounded.evolve h (effective (4*t^2/U)) s (register v)‖ ≤
        (4 * |t| / U + 4*C*t^2/U^2) * ‖v‖ := by
  have hh := h.property
  refine (spin_approximation h t s hu v).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (norm_nonneg _))
  calc
    _ ≤ 16*t^4/U^3 * (C*h.val*U/(4*t^2)) / h.val :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hh.le
    _ = _ := by field_simp; ring

end Dimer

end QM.Hubbard
end
