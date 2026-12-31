module

public import QM.Coherent.Oscillator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Factorization of the oscillator Hamiltonian

The matrix product a†a is defined on the second number-moment domain.
This domain agrees with the domain of multiplication by the oscillator
energy for nonzero level spacing.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp InnerProductSpace

/-- Occupation number as the composition of the two unbounded maps. -/
def number (v : domain) (ha : annihilation v ∈ domain) : Space :=
  creation ⟨annihilation v, ha⟩

private theorem upper_lower (v : domain) (n : ℕ) :
    upperSeq (annihilation v) n = (n : ℂ) * v.val n := by
  cases n with
  | zero => exact (show (0 : ℂ) = ((0 : ℕ) : ℂ) * v.val 0 by simp)
  | succ n =>
    change step n * annihilation v n = _
    rw [annihilation_apply, ← mul_assoc, step_sq, Nat.cast_succ]

theorem number_apply (v : domain) (ha : annihilation v ∈ domain) (n : ℕ) :
    number v ha n = (n : ℂ) * v.val n := upper_lower v n

theorem number_domain_iff (v : domain) :
    annihilation v ∈ domain ↔ Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖v.val n‖ ^ 2) := by
  rw [← upper_mem_iff, mem_two_iff]
  simp only [upper_lower, norm_mul, mul_pow, Complex.norm_natCast]

theorem number_form (v : domain) (ha : annihilation v ∈ domain) :
    ⟪v.val, number v ha⟫_ℂ = (‖annihilation v‖ : ℂ) ^ 2 := by
  exact (adjoint_pairing v ⟨annihilation v, ha⟩).symm.trans
    (inner_self_eq_norm_sq_to_K (annihilation v))

theorem number_expectation (α : ℂ) :
    ⟪state α, number (vector α) (annihilation_state_mem_domain α)⟫_ℂ =
      (intensity α : ℂ) := by
  have h := number_form (vector α) (annihilation_state_mem_domain α)
  rw [annihilation_eigenstate, norm_smul, norm_state, mul_one,
    ← Complex.ofReal_pow] at h
  exact h

def oscillatorAction (hbar ω : ℝ) (v : domain) (ha : annihilation v ∈ domain) : Space :=
  ((hbar * ω : ℝ) : ℂ) • (number v ha + (1 / 2 : ℂ) • v.val)

theorem oscillatorAction_apply (hbar ω : ℝ) (v : domain) (ha : annihilation v ∈ domain)
    (n : ℕ) : oscillatorAction hbar ω v ha n = (energy hbar ω n : ℂ) * v.val n := by
  change ((hbar * ω : ℝ) : ℂ) * (number v ha n + (1 / 2 : ℂ) * v.val n) = _
  rw [number_apply, energy]
  push_cast
  ring

theorem number_mem_energy_domain (hbar ω : ℝ) (v : domain) (ha : annihilation v ∈ domain) :
    Summable (fun n => ‖(energy hbar ω n : ℂ) * v.val n‖ ^ 2) := by
  simpa only [oscillatorAction_apply] using (norm_sq_hasSum (oscillatorAction hbar ω v ha)).summable

theorem energy_domain_iff (hbar ω : ℝ) (h : hbar * ω ≠ 0) (v : domain) :
    Summable (fun n => ‖(energy hbar ω n : ℂ) * v.val n‖ ^ 2) ↔ annihilation v ∈ domain := by
  refine ⟨fun hv => ?_, number_mem_energy_domain hbar ω v⟩
  rw [← upper_mem_iff]
  let w : Space := ((hbar * ω : ℝ) : ℂ)⁻¹ • hamiltonian hbar ω v.val hv - (1 / 2 : ℂ) • v.val
  have hw : upperSeq (annihilation v) = (w : ℕ → ℂ) := by
    funext n
    rw [upper_lower]
    change (n : ℂ) * v.val n =
      ((hbar * ω : ℝ) : ℂ)⁻¹ * ((energy hbar ω n : ℂ) * v.val n) - 1 / 2 * v.val n
    have hc : ((hbar * ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [show (energy hbar ω n : ℂ) = (n + 1 / 2 : ℂ) * ((hbar * ω : ℝ) : ℂ) by
      unfold energy; push_cast; ring]
    field_simp
    ring
  rw [hw]
  exact w.memℓp

theorem hamiltonian_factorization (hbar ω : ℝ) (v : domain)
    (ha : annihilation v ∈ domain) :
    hamiltonian hbar ω v.val (number_mem_energy_domain hbar ω v ha) =
    ((hbar * ω : ℝ) : ℂ) • (number v ha + (1 / 2 : ℂ) • v.val) := by
  apply lp.ext
  funext n
  exact (oscillatorAction_apply hbar ω v ha n).symm

theorem energy_expectation (hbar ω : ℝ) (α : ℂ) :
    ⟪state α, hamiltonian hbar ω (state α) (energy_second hbar ω α).summable⟫_ℂ =
      (meanEnergy hbar ω α : ℂ) := by
  have h : hamiltonian hbar ω (state α) (energy_second hbar ω α).summable =
      ((hbar * ω : ℝ) : ℂ) •
        (number (vector α) (annihilation_state_mem_domain α) + (1 / 2 : ℂ) • state α) :=
    hamiltonian_factorization hbar ω (vector α) (annihilation_state_mem_domain α)
  rw [h, inner_smul_right, inner_add_right, number_expectation, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_state, meanEnergy]
  push_cast
  ring

end QM.Coherent
end
