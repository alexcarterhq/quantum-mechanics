module

public import QM.ProductFormula.Probability
public import QM.Spin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A spin in two perpendicular fields

Use the X and Z Pauli Hamiltonians in energy units of one. Their commutator
has norm 2 and both nested commutators have norm 4. These numbers give
explicit accuracy certificates at a given number of pulses.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Spin

section Reflections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}

private theorem reflection_unitary (ha : IsSelfAdjoint A) (h₂ : A * A = 1) :
    A ∈ unitary (H →L[ℂ] H) := by
  constructor <;> rw [ha.star_eq, h₂]

omit [CompleteSpace H] in
theorem bracket_of_anticommute (hab : B * A = -(A * B)) :
    bracket A B = (2:ℝ) • (A * B) := by
  rw [bracket, hab, sub_neg_eq_add, two_smul]

omit [CompleteSpace H] in
theorem nested_of_anticommute (h₂ : A * A = 1) (hab : B * A = -(A * B)) :
    bracket A (bracket A B) = (4:ℝ) • B := by
  rw [bracket_of_anticommute hab, bracket, smul_mul_assoc, mul_smul_comm,
    mul_assoc A B, hab, mul_neg, ← mul_assoc A A, h₂, one_mul, smul_neg,
    sub_neg_eq_add, ← add_smul, show (2:ℝ) + 2 = 4 by norm_num]

end Reflections

theorem z_anticommutes_x : pauliZ * pauliX = -(pauliX * pauliZ) := by
  rw [pauliX, pauliZ, ← map_mul,
    ← map_mul (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)), ← map_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem spin_brackets :
    ‖bracket pauliX pauliZ‖ = 2 ∧
    ‖bracket pauliX (bracket pauliX pauliZ)‖ = 4 ∧
    ‖bracket pauliZ (bracket pauliZ pauliX)‖ = 4 := by
  have hx := reflection_unitary isSelfAdjoint_pauliX pauliX_sq
  have hz := reflection_unitary isSelfAdjoint_pauliZ pauliZ_sq
  have hzx : pauliX * pauliZ = -(pauliZ * pauliX) := by rw [z_anticommutes_x, neg_neg]
  rw [nested_of_anticommute pauliX_sq z_anticommutes_x,
    nested_of_anticommute pauliZ_sq hzx, bracket_of_anticommute z_anticommutes_x,
    norm_smul, norm_smul, norm_smul, CStarRing.norm_mem_unitary_mul _ hx,
    CStarRing.norm_of_mem_unitary hz, CStarRing.norm_of_mem_unitary hx]
  norm_num

theorem spin_pulses (h : Hbar) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖split h pauliX pauliZ (t/n) ^ n - evolve h (pauliX+pauliZ) t‖ ≤
      (t / h.val) ^ 2 / n ∧
    ‖strangStep h pauliX pauliZ (t/n) ^ n - evolve h (pauliX+pauliZ) t‖ ≤
      (|t| / h.val) ^ 3 / (2 * n ^ 2) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_brackets
  constructor
  · refine (trotter_error h _ _ isSelfAdjoint_pauliX isSelfAdjoint_pauliZ t hn).trans ?_
    unfold bracket at h₁
    rw [h₁]
    exact le_of_eq (by ring)
  · refine (strang_error h _ _ isSelfAdjoint_pauliX isSelfAdjoint_pauliZ t hn).trans ?_
    rw [h₂,h₃]
    exact le_of_eq (by ring)

end QM.ProductFormula
