module

public import QM.Hubbard.DimerBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Six-state action of the dimer

All hopping signs are derived in the CAR representation. Moving the
second fermion past the first reverses the sign. This selects the
antisymmetric combination of the two configurations with opposite spins.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

def wedge (i j : Orb) : Vec := create i (create j (vacuum Orb))

theorem wedge_ordered {i j : Orb} (h : i < j) : wedge i j = ket {i,j} := by
  rw [wedge, create_vacuum, create_of_notMem (show i ∉ ({j} : Finset Orb) by simp [h.ne]),
    sign_of_first (by simpa), one_smul]

theorem wedge_swap (i j : Orb) : wedge i j = -wedge j i := exchange_pair _ _ _

theorem wedge_self (i : Orb) : wedge i i = 0 := exclusion _ _

theorem w0 : wedge (up 0) (down 0) = e 0 := wedge_ordered (by decide)
theorem w1 : wedge (up 1) (down 1) = e 1 := wedge_ordered (by decide)
theorem w2 : wedge (up 0) (down 1) = e 2 := wedge_ordered (by decide)
theorem w3 : wedge (down 0) (up 1) = e 3 := wedge_ordered (by decide)
theorem w4 : wedge (up 0) (up 1) = e 4 := wedge_ordered (by decide)
theorem w5 : wedge (down 0) (down 1) = e 5 := wedge_ordered (by decide)

theorem wedge_action {A : Observable Site} (hv : A (vacuum Orb) = 0) (i j : Orb) :
    A (wedge i j) = create i (bracket A (create j) (vacuum Orb)) +
      bracket A (create i) (create j (vacuum Orb)) := by
  rw [wedge, bracket_apply, bracket_apply A (create j), hv, map_zero, zero_add]

def move : Observable Site := bond 0 1

theorem move_vacuum : move (vacuum Orb) = 0 := by
  simp [move, bond, hopping, add_apply, transfer, mul_apply_eq_comp]

theorem line_create (p q r : Site) (σ : Bool) :
    bracket (line p q) (create (label r σ)) = if q = r then create (label p σ) else 0 := by
  rw [line, bracket_sum_left, Finset.sum_eq_single σ]
  · simp [transfer_create]
  · intro τ _ hτ
    simp [transfer_create, hτ]
  · simp

theorem move_left (σ : Bool) :
    bracket move (create (label 0 σ)) = create (label 1 σ) := by
  rw [move, bond_eq, bracket_add_left, line_create, line_create]
  simp

theorem move_right (σ : Bool) :
    bracket move (create (label 1 σ)) = create (label 0 σ) := by
  rw [move, bond_eq, bracket_add_left, line_create, line_create]
  simp

theorem move0 : move (e 0) = e 2 - e 3 := by
  rw [← w0, wedge_action move_vacuum, move_left, move_left]
  change wedge (up 0) (down 1) + wedge (up 1) (down 0) = _
  rw [w2, wedge_swap, w3, sub_eq_add_neg]

theorem move1 : move (e 1) = e 2 - e 3 := by
  rw [← w1, wedge_action move_vacuum, move_right, move_right]
  change wedge (up 1) (down 0) + wedge (up 0) (down 1) = _
  rw [w2, wedge_swap, w3, add_comm, sub_eq_add_neg]

theorem move2 : move (e 2) = e 0 + e 1 := by
  rw [← w2, wedge_action move_vacuum, move_left, move_right]
  exact congrArg₂ (· + ·) w0 w1

theorem move3 : move (e 3) = -(e 0 + e 1) := by
  rw [← w3, wedge_action move_vacuum, move_left, move_right]
  change wedge (down 0) (up 0) + wedge (down 1) (up 1) = _
  rw [wedge_swap, wedge_swap (down 1), w0, w1]
  abel

theorem move4 : move (e 4) = 0 := by
  rw [← w4, wedge_action move_vacuum, move_left, move_right, exclusion, exclusion, zero_add]

theorem move5 : move (e 5) = 0 := by
  rw [← w5, wedge_action move_vacuum, move_left, move_right, exclusion, exclusion, zero_add]

theorem interaction_e (i : Fin 6) :
    interaction Site (e i) = if i.val < 2 then e i else 0 := by
  have hp : pairs (cfg i) = if i.val < 2 then 1 else 0 := by
    fin_cases i <;> decide
  rw [e, interaction_ket, hp]
  split <;> simp

theorem H_apply (t U : ℝ) (v : Vec) :
    H t U v = (-(t : ℂ)) • move v + (U : ℂ) • interaction Site v := by
  rw [H, hamiltonian, kinetic, Finset.sum_singleton, add_apply, smul_apply, smul_apply]
  rfl

theorem H_singlet (t U : ℝ) : H t U singlet = (-2 * (t : ℂ)) • plus := by
  rw [H_apply, singlet, plus, map_smul, map_smul, map_sub, map_sub, move2, move3,
    interaction_e, interaction_e]
  norm_num
  module

theorem H_plus (t U : ℝ) :
    H t U plus = (-2 * (t : ℂ)) • singlet + (U : ℂ) • plus := by
  rw [H_apply, plus, singlet, map_smul, map_smul, map_add, map_add, move0, move1,
    interaction_e, interaction_e]
  norm_num
  module

theorem H_minus (t U : ℝ) : H t U minus = (U : ℂ) • minus := by
  rw [H_apply, minus, map_smul, map_smul, map_sub, map_sub, move0, move1,
    interaction_e, interaction_e]
  norm_num

theorem H_triplets (t U : ℝ) (r s u : ℂ) : H t U (triplets r s u) = 0 := by
  rw [H_apply, triplets, triplet]
  simp only [map_smul, map_add, move2, move3, move4, move5, interaction_e]
  norm_num

theorem H_evenOdd (t U : ℝ) (x y z : ℂ) :
    H t U (evenOdd x y z) = evenOdd (-2*t*y) (-2*t*x+U*y) (U*z) := by
  rw [evenOdd, evenOdd, map_add, map_add, map_smul, map_smul, map_smul,
    H_singlet, H_plus, H_minus]
  module

theorem H_state (t U : ℝ) (x y z r s u : ℂ) :
    H t U (state x y z r s u) = state (-2*t*y) (-2*t*x+U*y) (U*z) 0 0 0 := by
  rw [state, map_add, H_evenOdd, H_triplets, add_zero, evenOdd_state]

end Dimer

end QM.Hubbard
end
