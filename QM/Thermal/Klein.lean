module

public import QM.Thermal.Spectral
public import QM.Thermal.Tangent
public import QuantumInfo.Entropy.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Klein inequality for density matrices

For arbitrary normalized states ρ and σ the quantum relative entropy
dominates half the squared Hilbert–Schmidt distance. We keep the infinite
value when support inclusion fails. Zero eigenvalues of either state are
allowed. There is no commutativity hypothesis.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace
open HermitianMat

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem trace_left (A B : HermitianMat d ℂ) (f : ℝ → ℝ) :
    (A.cfc f).trace = ∑ i, ∑ j, f (level A i) * overlap A B i j := by
  simp only [trace_cfc_eq, ← Finset.mul_sum, overlap_row, mul_one]

theorem trace_right (A B : HermitianMat d ℂ) (g : ℝ → ℝ) :
    (B.cfc g).trace = ∑ i, ∑ j, g (level B j) * overlap A B i j := by
  rw [Finset.sum_comm]
  simp only [trace_cfc_eq, ← Finset.mul_sum, overlap_column, mul_one]

theorem norm_sub_expansion (A B : HermitianMat d ℂ) :
    ‖A - B‖ ^ 2 / 2 =
      ∑ i, ∑ j, ((level A i - level B j) ^ 2 / 2) * overlap A B i j := by
  have ha : ⟪A, A⟫ = (A.cfc fun x => x * x).trace := by
    simpa only [cfc_id, id_eq] using inner_cfc_same A id id
  have hb : ⟪B, B⟫ = (B.cfc fun x => x * x).trace := by
    simpa only [cfc_id, id_eq] using inner_cfc_same B id id
  have hab := inner_cfc_pair A B id id
  simp only [cfc_id, id_eq] at hab
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq A, ← real_inner_self_eq_norm_sq B,
    ha, hb, hab, trace_left A B, trace_right A B]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem entropy_expansion (ρ σ : MState d) :
    ⟪ρ.M, ρ.M.log - σ.M.log⟫ =
      ∑ i, ∑ j, (level ρ.M i * (Real.log (level ρ.M i) - Real.log (level σ.M j)) -
        level ρ.M i + level σ.M j) * overlap ρ.M σ.M i j := by
  have ha : ⟪ρ.M, ρ.M.log⟫ = (ρ.M.cfc fun x => x * Real.log x).trace := by
    simpa only [cfc_id, id_eq, HermitianMat.log] using inner_cfc_same ρ.M id Real.log
  have hab := inner_cfc_pair ρ.M σ.M id Real.log
  have hρ := trace_left ρ.M σ.M id
  have hσ := trace_right ρ.M σ.M id
  simp only [cfc_id, id_eq] at hab hρ hσ
  have ht : ⟪ρ.M, ρ.M.log - σ.M.log⟫ =
      ⟪ρ.M, ρ.M.log⟫ - ⟪ρ.M, σ.M.log⟫ - ρ.M.trace + σ.M.trace := by
    rw [inner_sub_right, ρ.tr, σ.tr, sub_add_cancel]
  rw [ht, ha, HermitianMat.log, hab, hρ, hσ, trace_left ρ.M σ.M]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A zero mode of σ cannot overlap a positive mode of ρ under the support condition. -/
theorem unsupported_overlap {ρ σ : MState d} (hk : σ.M.ker ≤ ρ.M.ker)
    (i j : d) (hj : level σ.M j = 0) :
    level ρ.M i * overlap ρ.M σ.M i j = 0 := by
  let bad (i j : d) :=
    (level ρ.M i - level ρ.M i * (if level σ.M j = 0 then 0 else 1)) * overlap ρ.M σ.M i j
  have hbad (a b : d) : 0 ≤ bad a b := by
    unfold bad
    split
    · rw [mul_zero, sub_zero]
      exact mul_nonneg (ρ.eigenvalue_nonneg a) (overlap_nonneg _ _ _ _)
    · simp
  have hz : ∑ a, ∑ b, bad a b = 0 := by
    have ht := trace_left ρ.M σ.M id
    have h := inner_cfc_pair ρ.M σ.M id (fun y => if y = 0 then 0 else 1)
    simp only [cfc_id, id_eq, ← supportProj_eq_cfc, inner_supportProj_of_ker_le hk] at h ht
    simp only [bad, sub_mul, Finset.sum_sub_distrib, ← ht, ← h, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => hbad a b)).mp hz i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hbad i b)).mp hi j (Finset.mem_univ j)
  simpa only [bad, hj, ↓reduceIte, mul_zero, sub_zero] using hij

theorem klein_on_support {ρ σ : MState d} (hk : σ.M.ker ≤ ρ.M.ker) :
    ‖ρ.M - σ.M‖ ^ 2 / 2 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  rw [norm_sub_expansion, entropy_expansion]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rcases (σ.eigenvalue_nonneg j).eq_or_lt with hz | hp
  · have hj : level σ.M j = 0 := hz.symm
    rcases mul_eq_zero.mp (unsupported_overlap hk i j hj) with hi | ho
    · simp [hi, hj]
    · simp [ho]
  · exact mul_le_mul_of_nonneg_right (entropy_tangent
      ⟨ρ.eigenvalue_nonneg i, ρ.eigenvalue_le_one i⟩ ⟨hp, σ.eigenvalue_le_one j⟩)
      (overlap_nonneg ρ.M σ.M i j)

theorem klein (ρ σ : MState d) :
    ((‖ρ.M - σ.M‖ ^ 2 / 2 : ℝ) : EReal) ≤ (qRelativeEnt ρ σ).toEReal := by
  by_cases hk : σ.M.ker ≤ ρ.M.ker
  · rw [qRelativeEnt_ker hk]
    exact EReal.coe_le_coe_iff.mpr (klein_on_support hk)
  · rw [qRelativeEnt_eq_top_iff.mpr hk]
    exact le_top

theorem relative_zero_iff (ρ σ : MState d) : qRelativeEnt ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro h
    have hl := klein ρ σ
    rw [h, ENNReal.toEReal_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hl
    apply MState.M_Injective
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ρ.M - σ.M)]))
  · rintro rfl
    exact qRelEntropy_self _

end QM.Thermal
end
