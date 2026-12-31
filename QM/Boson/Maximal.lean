module

public import QM.Boson.Basis
public import Physlib.QuantumMechanics.Operators.Unbounded

/-!
# Maximal operators from the occupation matrix

For a core map A, the Hilbert adjoint of its restriction has coefficients
⟨A|n⟩, x⟩. The sequence being in ℓ² is both necessary and sufficient for
domain membership. This gives a concrete test even for unbounded matrices.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

abbrev Operator (ι : Type*) := Space ι →ₗ.[ℂ] Space ι

/-- Realize an algebraic operator on the Hilbert space, with the core as domain. -/
def onCore (A : CoreOp ι) : Operator ι where
  domain := core ι
  toFun := (core ι).subtype.comp A

@[simp] theorem onCore_domain (A : CoreOp ι) : (onCore A).domain = core ι := rfl

theorem onCore_apply (A : CoreOp ι) (x : core ι) : onCore A x = A x := rfl

theorem onCore_dense (A : CoreOp ι) : (onCore A).HasDenseDomain := core_dense

/-- A pair of matrices adjoint on the algebraic core. -/
def CorePair (A B : CoreOp ι) : Prop :=
  ∀ x y : core ι, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ

variable {A B : CoreOp ι}

theorem corePair_of_basis
    (h : ∀ n m, ⟪A (e n), e m⟫_ℂ = ⟪e n, B (e m)⟫_ℂ) : CorePair A B := by
  intro x y
  induction x using core_induction with
  | he n =>
    induction y using core_induction with
    | he m => exact h n m
    | hz => simp
    | ha _ _ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | hs c v h₁ =>
      rw [map_smul]
      exact (inner_smul_right (A (e n)) v c).trans ((congrArg (c * ·) h₁).trans
        (inner_smul_right (e n) (B v) c).symm)
  | hz => simp
  | ha _ _ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
  | hs c u h₁ =>
    rw [map_smul]
    exact (inner_smul_left (A u) y c).trans ((congrArg (conj c * ·) h₁).trans
      (inner_smul_left u (B y) c).symm)

theorem CorePair.formal (h : CorePair A B) :
    (onCore A).IsFormalAdjoint (onCore B) := h

theorem CorePair.symm (h : CorePair A B) : CorePair B A := h.formal.symm

theorem CorePair.closable (h : CorePair A B) : (onCore A).IsClosable :=
  LinearPMap.isClosable_of_exists_dense_formalAdjoint (onCore_dense A)
    ⟨onCore B, onCore_dense B, h.symm.formal⟩

/-- The maximal operator with conjugate-transposed core matrix. -/
def maximalAdjoint (A : CoreOp ι) : Operator ι := (onCore A).adjoint

theorem maximal_closed (A : CoreOp ι) : (maximalAdjoint A).IsClosed :=
  LinearPMap.adjoint_isClosed (onCore_dense A)

theorem CorePair.le_maximal (h : CorePair A B) : onCore A ≤ maximalAdjoint B :=
  h.symm.formal.le_adjoint (onCore_dense B)

theorem CorePair.maximal_dense (h : CorePair A B) : (maximalAdjoint B).HasDenseDomain :=
  (onCore_dense A).mono h.le_maximal.1

theorem CorePair.maximal_apply (h : CorePair A B) (x : core ι) :
    maximalAdjoint B (Submodule.inclusion h.le_maximal.1 x) = (A x : Space ι) :=
  (LinearPMap.apply_comp_inclusion h.le_maximal x).symm

theorem maximal_pairing (A : CoreOp ι) (x : (maximalAdjoint A).domain) (y : core ι) :
    ⟪(y : Space ι), maximalAdjoint A x⟫_ℂ = ⟪(A y : Space ι), (x : Space ι)⟫_ℂ :=
  (LinearPMap.adjoint_isFormalAdjoint (onCore_dense A)).symm y x |>.symm

def row (A : CoreOp ι) (x : Space ι) (n : Occupation ι) : ℂ :=
  ⟪(A (e n) : Space ι), x⟫_ℂ

theorem maximal_apply (A : CoreOp ι) (x : (maximalAdjoint A).domain) (n : Occupation ι) :
    maximalAdjoint A x n = row A x.val n := by
  rw [← inner_ket_left, ← coe_e, maximal_pairing]
  rfl

/-- No extra boundary condition at high occupation is assumed here. -/
theorem maximal_domain_iff (A : CoreOp ι) (x : Space ι) :
    x ∈ (maximalAdjoint A).domain ↔ Memℓp (row A x) 2 := by
  constructor
  · intro hx
    have he : (fun n => maximalAdjoint A ⟨x, hx⟩ n) = row A x :=
      funext (maximal_apply A ⟨x, hx⟩)
    rw [← he]
    exact (maximalAdjoint A ⟨x, hx⟩).memℓp
  intro hx
  let y : Space ι := ⟨row A x, hx⟩
  refine LinearPMap.mem_adjoint_domain_of_exists x ⟨y, ?_⟩
  change ∀ v : core ι, ⟪y, (v : Space ι)⟫_ℂ = ⟪x, (A v : Space ι)⟫_ℂ
  intro v
  induction v using core_induction with
  | he n =>
    rw [coe_e, inner_ket_right]
    exact inner_conj_symm (𝕜 := ℂ) x (A (e n) : Space ι)
  | hz => simp
  | ha _ _ h₁ h₂ =>
    rw [map_add, Submodule.coe_add, Submodule.coe_add, inner_add_right, inner_add_right, h₁, h₂]
  | hs _ _ h₁ =>
    rw [map_smul, Submodule.coe_smul, Submodule.coe_smul, inner_smul_right, inner_smul_right, h₁]

theorem maximal_adjoint_eq_closure (h : CorePair A B) :
    (maximalAdjoint A).adjoint = (onCore A).closure :=
  LinearPMap.IsUnbounded.adjoint_adjoint_eq_closure ⟨onCore_dense A, h.closable⟩

end QM.Boson
end
