module

public import QM.Boson.Occupation

/-!
# Annihilation and creation on the full Fock space

The algebraic ladder operators preserve the number-state span. Their
closures are the maximal weighted shifts on ℓ² and are one another's
Hilbert adjoints, including equality of domains.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algebraic lowering operator on the dense core. -/
def ann (i : ι) : CoreOp ι := onBasis fun n => root (n i) • e (down i n)

/-- Algebraic raising operator on the dense core. -/
def cre (i : ι) : CoreOp ι := onBasis fun n => root (n i + 1) • e (up i n)

@[simp] theorem ann_e (i : ι) (n : Occupation ι) :
    ann i (e n) = root (n i) • e (down i n) := onBasis_e _ _

@[simp] theorem cre_e (i : ι) (n : Occupation ι) :
    cre i (e n) = root (n i + 1) • e (up i n) := onBasis_e _ _

@[simp] theorem ann_vacuum (i : ι) : ann i (e 0) = 0 := by simp

@[simp] theorem cre_vacuum (i : ι) : cre i (e 0) = e (up i 0) := by simp

theorem ladder_pair (i : ι) : CorePair (ann i) (cre i) := by
  apply corePair_of_basis
  intro n m
  rw [ann_e, cre_e]
  change ⟪((root (n i) • e (down i n) : core ι) : Space ι), (e m : Space ι)⟫_ℂ =
    ⟪(e n : Space ι), ((root (m i + 1) • e (up i m) : core ι) : Space ι)⟫_ℂ
  rw [Submodule.coe_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, conj_root,
    coe_e, coe_e, coe_e, coe_e, inner_ket_left, inner_ket_left, ket_apply, ket_apply]
  by_cases hn : n = up i m
  · subst n
    simp
  rw [ite_eq_right (Ne.symm hn), mul_zero]
  by_cases hi : n i = 0
  · rw [hi, root_zero, zero_mul]
  have hm : m ≠ down i n := fun h => hn (by rw [h, up_down hi])
  rw [ite_eq_right hm, mul_zero]

theorem cre_grade (i : ι) : Homogeneous (cre i) 0 1 := by
  intro n m h
  rw [cre_e, Submodule.coe_smul, coe_e] at h
  by_cases hm : up i n = m
  · subst m
    simp
  simp [hm] at h

theorem ann_grade (i : ι) : Homogeneous (ann i) 1 0 :=
  (ladder_pair i).symm.reverse_grade (cre_grade i)

/-- The closed annihilation operator. -/
def annihilation (i : ι) : Operator ι := maximalAdjoint (cre i)

/-- The closed creation operator. -/
def creation (i : ι) : Operator ι := maximalAdjoint (ann i)

theorem closure_ann (i : ι) : (onCore (ann i)).closure = annihilation i :=
  (ladder_pair i).closure_eq (ann_grade i)

theorem closure_cre (i : ι) : (onCore (cre i)).closure = creation i :=
  (ladder_pair i).symm.closure_eq (cre_grade i)

theorem annihilation_adjoint (i : ι) : (annihilation i).adjoint = creation i :=
  (ladder_pair i).symm.maximal_adjoint (cre_grade i)

theorem creation_adjoint (i : ι) : (creation i).adjoint = annihilation i :=
  (ladder_pair i).maximal_adjoint (ann_grade i)

theorem annihilation_closed (i : ι) : (annihilation i).IsClosed := maximal_closed _

theorem creation_closed (i : ι) : (creation i).IsClosed := maximal_closed _

theorem annihilation_dense (i : ι) : (annihilation i).HasDenseDomain :=
  (ladder_pair i).maximal_dense

theorem creation_dense (i : ι) : (creation i).HasDenseDomain :=
  (ladder_pair i).symm.maximal_dense

theorem core_le_annihilation (i : ι) : core ι ≤ (annihilation i).domain :=
  (ladder_pair i).le_maximal.1

theorem core_le_creation (i : ι) : core ι ≤ (creation i).domain :=
  (ladder_pair i).symm.le_maximal.1

theorem annihilation_core (i : ι) (x : core ι) :
    annihilation i ⟨x.val, core_le_annihilation i x.property⟩ = (ann i x : Space ι) :=
  (ladder_pair i).maximal_apply x

theorem creation_core (i : ι) (x : core ι) :
    creation i ⟨x.val, core_le_creation i x.property⟩ = (cre i x : Space ι) :=
  (ladder_pair i).symm.maximal_apply x

theorem cre_row (i : ι) (x : Space ι) (n : Occupation ι) :
    row (cre i) x n = root (n i + 1) * x (up i n) := by
  rw [row, cre_e, Submodule.coe_smul, coe_e, inner_smul_left, conj_root, inner_ket_left]

theorem ann_row (i : ι) (x : Space ι) (n : Occupation ι) :
    row (ann i) x n = root (n i) * x (down i n) := by
  rw [row, ann_e, Submodule.coe_smul, coe_e, inner_smul_left, conj_root, inner_ket_left]

theorem annihilation_apply (i : ι) (x : (annihilation i).domain) (n : Occupation ι) :
    annihilation i x n = root (n i + 1) * x.val (up i n) :=
  (maximal_apply (cre i) x n).trans (cre_row i x.val n)

theorem creation_apply (i : ι) (x : (creation i).domain) (n : Occupation ι) :
    creation i x n = root (n i) * x.val (down i n) :=
  (maximal_apply (ann i) x n).trans (ann_row i x.val n)

theorem adjoint_pairing (i : ι) (x : (annihilation i).domain) (y : (creation i).domain) :
    ⟪annihilation i x, y.val⟫_ℂ = ⟪x.val, creation i y⟫_ℂ := by
  have h : (creation i).IsFormalAdjoint (annihilation i) := by
    rw [← annihilation_adjoint]
    exact LinearPMap.adjoint_isFormalAdjoint (annihilation_dense i)
  exact h.symm x y

end QM.Boson
end
