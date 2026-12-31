module

public import QM.Boson.Number

/-!
# Second quantization of a finite one-body matrix

For a matrix A the number-conserving core action is the sum of all
transfers Aᵢⱼ aᵢ† aⱼ. The maximal closed action is the adjoint of the
core action for Aᴴ. The cutoff theorem proves adjoint equality and
self-adjointness for Hermitian A, allowing arbitrary mode mixing.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def transfer (i j : ι) : CoreOp ι := cre i * ann j

theorem transfer_e (i j : ι) (n : Occupation ι) :
    transfer i j (e n) =
      (root (n j) * root (down j n i + 1)) • e (up i (down j n)) := by
  rw [transfer, mul_apply_eq_comp, ann_e, map_smul, cre_e, smul_smul]

theorem transfer_pair (i j : ι) : CorePair (transfer i j) (transfer j i) := by
  intro x y
  rw [transfer, transfer, mul_apply_eq_comp, mul_apply_eq_comp,
    (ladder_pair i).symm, ladder_pair j]

theorem transfer_grade (i j : ι) : Homogeneous (transfer i j) 0 0 := by
  intro n m h
  by_cases he : up i (down j n) = m
  · by_cases hj : n j = 0
    · simp [transfer_e, hj] at h
    rw [← he, grade_up, grade_down hj, Nat.add_zero]
  simp [transfer_e, he] at h

/-- The differential second quantization on finite superpositions. -/
def dGammaCore (A : Matrix ι ι ℂ) : CoreOp ι :=
  ∑ i, ∑ j, A i j • transfer i j

theorem dGammaCore_apply (A : Matrix ι ι ℂ) (x : core ι) :
    dGammaCore A x = ∑ i, ∑ j, A i j • transfer i j x := by
  simp only [dGammaCore, LinearMap.sum_apply, LinearMap.smul_apply]

theorem dGammaCore_pair (A : Matrix ι ι ℂ) :
    CorePair (dGammaCore A) (dGammaCore Aᴴ) := by
  intro x y
  rw [dGammaCore_apply, dGammaCore_apply]
  simp only [sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply]
  exact (inner_smul_left (transfer i j x) y (A i j)).trans
    ((congrArg (conj (A i j) * ·) (transfer_pair i j x y)).trans
      (inner_smul_right x (transfer j i y) (conj (A i j))).symm)

theorem dGammaCore_grade (A : Matrix ι ι ℂ) :
    Homogeneous (dGammaCore A) 0 0 := by
  intro n m h
  by_contra he
  have hz (i j : ι) : (transfer i j (e n) : Space ι) m = 0 :=
    Classical.byContradiction fun hne => he (transfer_grade i j n m hne)
  apply h
  rw [dGammaCore_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, hz, smul_zero, Finset.sum_const_zero]

@[simp] theorem dGammaCore_vacuum (A : Matrix ι ι ℂ) : dGammaCore A (e 0) = 0 := by
  simp [dGammaCore_apply, transfer, mul_apply_eq_comp]

/-- A closed operator, without assuming that A is invertible or positive. -/
def dGamma (A : Matrix ι ι ℂ) : Operator ι := maximalAdjoint (dGammaCore Aᴴ)

theorem dGamma_closed (A : Matrix ι ι ℂ) : (dGamma A).IsClosed :=
  maximal_closed _

theorem dGamma_dense (A : Matrix ι ι ℂ) : (dGamma A).HasDenseDomain :=
  (dGammaCore_pair A).maximal_dense

theorem dGamma_closure (A : Matrix ι ι ℂ) :
    (onCore (dGammaCore A)).closure = dGamma A :=
  (dGammaCore_pair A).closure_eq (dGammaCore_grade A)

theorem dGamma_adjoint (A : Matrix ι ι ℂ) : (dGamma A).adjoint = dGamma Aᴴ := by
  unfold dGamma
  rw [Matrix.conjTranspose_conjTranspose]
  exact (dGammaCore_pair A).symm.maximal_adjoint (dGammaCore_grade Aᴴ)

theorem dGamma_selfAdjoint {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsSelfAdjoint (dGamma A) := by
  change (dGamma A).adjoint = dGamma A
  rw [dGamma_adjoint, hA.eq]

theorem core_le_dGamma (A : Matrix ι ι ℂ) : core ι ≤ (dGamma A).domain :=
  (dGammaCore_pair A).le_maximal.1

theorem dGamma_on_core (A : Matrix ι ι ℂ) (x : core ι) :
    dGamma A ⟨x.val, core_le_dGamma A x.property⟩ = (dGammaCore A x : Space ι) :=
  (dGammaCore_pair A).maximal_apply x

theorem dGamma_vacuum (A : Matrix ι ι ℂ) :
    dGamma A ⟨vacuum ι, core_le_dGamma A (ket_mem_core 0)⟩ = 0 := by
  have he := dGamma_on_core A (e 0)
  rw [dGammaCore_vacuum, Submodule.coe_zero] at he
  exact (congrArg (dGamma A) (Subtype.ext (coe_e 0).symm)).trans he

/-- A diagonal one-body energy gives a sum of occupied one-body energies. -/
theorem dGammaCore_diagonal (f : ι → ℝ) :
    dGammaCore (Matrix.diagonal (fun i => (f i : ℂ))) =
      diagonalCore (fun n => ∑ i, f i * n i) := by
  apply coreOp_ext
  intro n
  rw [dGammaCore_apply, diagonalCore_e, Complex.ofReal_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, Matrix.diagonal_apply_eq, transfer, mul_apply_eq_comp,
    cre_ann_e, smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), zero_smul]
  · simp

theorem dGamma_diagonal (f : ι → ℝ) :
    dGamma (Matrix.diagonal (fun i => (f i : ℂ))) = diagonal (fun n => ∑ i, f i * n i) := by
  rw [← dGamma_closure, dGammaCore_diagonal, diagonal_closure]

theorem dGamma_identity : dGamma (1 : Matrix ι ι ℂ) = number ι := by
  simpa [number, grade] using dGamma_diagonal (ι := ι) (fun _ => 1)

end QM.Boson
end
