module

public import QM.Fermion.Measurement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Majorana normalization

We use γ₀ = a† + a and γ₁ = i(a† − a). A simultaneous sign change of
the second operator in each pair corresponds to the opposite orientation.
The same-index anticommutator 2I implies γ² = I by scalar cancellation.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open Complex (I)

/-- A same-index anticommutator fixes the square on any complex Hilbert space. -/
theorem square_of_self_anticommutator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H)
    (h : A * A + A * A = (2 : ℂ) • (1 : H →L[ℂ] H)) : A * A = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
  rw [two_smul]
  exact congrArg (fun B : H →L[ℂ] H => B v) h

def majoranaPhase (b n : Bool) : ℂ := if b then (if n then -I else I) else 1

theorem majoranaPhase_pair (b c n : Bool) :
    majoranaPhase c n * majoranaPhase b (!n) +
      majoranaPhase b n * majoranaPhase c (!n) = if b = c then 2 else 0 := by
  cases b <;> cases c <;> cases n <;> norm_num [majoranaPhase]

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def majorana (i : ι) (b : Bool) : Op ι :=
  if b then I • (create i - annihilate i) else create i + annihilate i

theorem majorana_ket (i : ι) (b : Bool) (s : Finset ι) :
    majorana i b (ket s) = (majoranaPhase b (filled i s) * sign i s) • ket (toggle i s) := by
  cases b <;> cases h : filled i s <;>
    simp [majorana, majoranaPhase, create, annihilate, ladder_ket, h, smul_smul]

theorem majorana_selfAdjoint (i : ι) (b : Bool) : IsSelfAdjoint (majorana i b) := by
  cases b
  · change star (create i + annihilate i) = _
    rw [ContinuousLinearMap.star_eq_adjoint, map_add,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_create, star_annihilate, add_comm]
    rfl
  · change star (I • (create i - annihilate i)) = _
    rw [star_smul, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_create, star_annihilate, ← neg_sub (create i) (annihilate i)]
    apply ContinuousLinearMap.ext
    intro v
    change star I • (-((create i - annihilate i) v)) = I • (create i - annihilate i) v
    rw [Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

theorem majorana_pair_ket (i : ι) (b c : Bool) (s : Finset ι) :
    (majorana i b * majorana i c) (ket s) =
      (majoranaPhase c (filled i s) * majoranaPhase b (!(filled i s))) • ket s := by
  rw [mul_apply_eq_comp, majorana_ket, map_smul, majorana_ket, filled_toggle,
    sign_toggle_same, toggle_twice, smul_smul, mul_mul_mul_comm, sign_square, mul_one]

theorem majorana_exchange {i j : ι} (hij : i ≠ j) (b c : Bool) :
    majorana i b * majorana j c = -(majorana j c * majorana i b) := by
  apply op_ext
  intro s
  rw [neg_apply, mul_apply_eq_comp, mul_apply_eq_comp, majorana_ket, majorana_ket,
    map_smul, map_smul, majorana_ket, majorana_ket, filled_toggle_other hij,
    filled_toggle_other hij.symm, toggle_commute i j, smul_smul, smul_smul,
    mul_mul_mul_comm, mul_mul_mul_comm (majoranaPhase b _), exchange_sign hij,
    mul_neg, neg_smul, mul_comm (majoranaPhase c _)]

theorem majorana_car (i j : ι) (b c : Bool) :
    majorana i b * majorana j c + majorana j c * majorana i b =
      if i = j ∧ b = c then (2 : ℂ) • (1 : Op ι) else 0 := by
  by_cases h : i = j
  · subst j
    apply op_ext
    intro s
    rw [add_apply, majorana_pair_ket, majorana_pair_ket, ← add_smul, majoranaPhase_pair]
    by_cases hb : b = c <;> simp [hb]
  · rw [majorana_exchange h, neg_add_cancel, ite_eq_right (by simp [h])]

theorem majorana_square (i : ι) (b : Bool) : majorana i b * majorana i b = 1 := by
  apply square_of_self_anticommutator
  rw [majorana_car, ite_eq_left ⟨rfl, rfl⟩]

theorem majorana_unitary (i : ι) (b : Bool) : majorana i b ∈ unitary (Op ι) := by
  rw [Unitary.mem_iff, (majorana_selfAdjoint i b).star_eq, majorana_square]
  exact ⟨rfl, rfl⟩

theorem majorana_not_double (i : ι) (b : Bool) :
    majorana i b * majorana i b ≠ (2 : ℂ) • (1 : Op ι) := by
  rw [majorana_square]
  intro he
  have hv := congrArg (fun A : Op ι => A (ket ∅)) he
  change ket (∅ : Finset ι) = (2 : ℂ) • ket (∅ : Finset ι) at hv
  rw [two_smul, eq_comm, add_eq_left] at hv
  exact ket_ne_zero _ hv

/-- Mode parity is positive on an empty mode and negative on an occupied mode. -/
theorem majorana_parity (i : ι) :
    (-I) • (majorana i false * majorana i true) = 1 - (2 : ℂ) • occupation i := by
  apply op_ext
  intro s
  rw [smul_apply, majorana_pair_ket, sub_apply, smul_apply, occupation_ket, smul_smul]
  by_cases h : i ∈ s <;> simp [filled, majoranaPhase, h, two_smul]

end QM.Fermion
end
