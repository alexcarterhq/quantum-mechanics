module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import QM.Rutherford.Phase
import Mathlib.Tactic.Ring

/-!
# Shifted Legendre coefficients and a first-order identity
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open Polynomial Finset

/-- P_l(1−2u). Thus forward scattering corresponds to u = 0. -/
def angular (l : ℕ) (u : ℂ) : ℂ := aeval u (shiftedLegendre l)

def coefficient (l k : ℕ) : ℂ := ((shiftedLegendre l).coeff k : ℂ)

theorem coefficient_eq (l k : ℕ) :
    coefficient l k = (-1 : ℂ)^k * (l.choose k : ℂ) * ((l+k).choose l : ℂ) := by
  unfold coefficient
  rw [coeff_shiftedLegendre]
  push_cast
  rfl

@[simp] theorem coefficient_zero (l : ℕ) : coefficient l 0 = 1 := by
  simp [coefficient_eq]

@[simp] theorem coefficient_next (l : ℕ) : coefficient l (l+1) = 0 := by
  simp [coefficient_eq]

theorem angular_eq (l : ℕ) (u : ℂ) :
    angular l u = ∑ k ∈ range (l+1), coefficient l k * u^k := by
  change eval₂ (Int.castRingHom ℂ) u (shiftedLegendre l) = _
  rw [eval₂_eq_sum_range, natDegree_shiftedLegendre]
  rfl

@[simp] theorem angular_forward (l : ℕ) : angular l 0 = 1 := by
  change eval₂ (Int.castRingHom ℂ) 0 (shiftedLegendre l) = _
  rw [eval₂_at_zero]
  exact coefficient_zero l

@[simp] theorem angular_backward (l : ℕ) : angular l 1 = (-1 : ℂ)^l := by
  have he := shiftedLegendre_eval_symm l (1 : ℂ)
  rw [sub_self] at he
  change angular l 1 = (-1 : ℂ)^l * angular l 0 at he
  rwa [angular_forward,mul_one] at he

theorem coefficient_sum (l : ℕ) :
    ∑ k ∈ range (l+1), coefficient l k = (-1 : ℂ)^l := by
  simpa only [angular_eq,one_pow,mul_one] using angular_backward l

/-- Equivalent to (l+1 + u∂ᵤ)P_l = (l+1 − u∂ᵤ)P_{l+1}. -/
theorem coefficient_step (l k : ℕ) (hk : k ≤ l+1) :
    ((l : ℂ)+1+k) * coefficient l k = ((l : ℂ)+1-k) * coefficient (l+1) k := by
  have h₁ := congrArg (fun n : ℕ => (n : ℂ)) (Nat.choose_mul_succ_eq l k)
  have h₂ := congrArg (fun n : ℕ => (n : ℂ)) (Nat.add_one_mul_choose_eq (l+k) l)
  rw [show l+k+1=l+1+k by omega] at h₂
  push_cast [Nat.cast_sub hk] at h₁ h₂
  rw [coefficient_eq,coefficient_eq]
  calc
    _ = (-1 : ℂ)^k * (l.choose k : ℂ) * (((l : ℂ)+1+k) * ((l+k).choose l : ℂ)) := by ring
    _ = (-1 : ℂ)^k * ((l.choose k : ℂ) * (l+1)) * ((l+1+k).choose (l+1) : ℂ) := by
      rw [h₂]
      ring
    _ = _ := by rw [h₁]; ring

end QM.Rutherford
