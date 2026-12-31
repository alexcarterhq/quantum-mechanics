module

public import QM.Boson

/-!
# The finite-site Bose–Hubbard Hamiltonian

The Hilbert space allows every particle number. A is the one-particle
energy matrix (including hopping and site offsets), and U assigns a
real on-site pair energy. We close the *sum* of the two core terms.
This construction allows sign changes and accidental cancellations.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

variable {ι : Type*} [Fintype ι]

/-- Interaction energy of one number state. Each unordered on-site
pair contributes exactly one copy of the local U. -/
def interaction (U : ι → ℝ) (n : Occupation ι) : ℝ :=
  ∑ i, (U i / 2) * ((n i : ℝ) * (n i - 1))

@[simp] theorem interaction_vacuum (U : ι → ℝ) : interaction U 0 = 0 := by
  simp [interaction]

@[simp] theorem interaction_zero (n : Occupation ι) : interaction 0 n = 0 := by
  simp [interaction]

theorem interaction_simple (U : ι → ℝ) {n : Occupation ι} (hn : ∀ i, n i ≤ 1) :
    interaction U n = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : n i = 0 ∨ n i = 1 := by have := hn i; omega
  rcases h with h | h <;> simp [h]

variable [DecidableEq ι]

/-- The normal-ordered on-site operator a† a† a a on the finite span. -/
def quartic (i : ι) : CoreOp ι := cre i * (cre i * ann i) * ann i

theorem quartic_e (i : ι) (n : Occupation ι) :
    quartic i (e n) = ((n i : ℂ) * (n i - 1)) • e n := by
  have he := congrArg (fun T : CoreOp ι => cre i (T (ann i (e n)))) (ann_cre_same i)
  change cre i (ann i (cre i (ann i (e n)))) =
    cre i (cre i (ann i (ann i (e n))) + ann i (e n)) at he
  rw [map_add, cre_ann_e, map_smul, map_smul, cre_ann_e, smul_smul] at he
  change cre i (cre i (ann i (ann i (e n)))) = _
  rw [eq_sub_of_add_eq he.symm, ← sub_smul, mul_sub, mul_one]

theorem interaction_quartic (U : ι → ℝ) :
    diagonalCore (interaction U) = ∑ i, ((U i / 2 : ℝ) : ℂ) • quartic i := by
  refine coreOp_ext fun n => ?_
  rw [diagonalCore_e, interaction, Complex.ofReal_sum, Finset.sum_smul, LinearMap.sum_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one,
    LinearMap.smul_apply, quartic_e, smul_smul]

def matrix (A : Matrix ι ι ℂ) (U : ι → ℝ) : CoreOp ι :=
  dGammaCore A + diagonalCore (interaction U)

theorem matrix_apply (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : core ι) :
    matrix A U x = dGammaCore A x + diagonalCore (interaction U) x := rfl

theorem matrix_pair (A : Matrix ι ι ℂ) (U : ι → ℝ) : CorePair (matrix A U) (matrix Aᴴ U) := by
  intro x y
  rw [matrix_apply, matrix_apply, inner_add_left, inner_add_right, dGammaCore_pair A,
    diagonalCore_pair _]

theorem matrix_grade (A : Matrix ι ι ℂ) (U : ι → ℝ) : Homogeneous (matrix A U) 0 0 := by
  intro n m hm
  by_contra he
  have h₁ : (dGammaCore A (e n) : Space ι) m = 0 :=
    Classical.byContradiction fun hn => he (dGammaCore_grade A n m hn)
  have h₂ : (diagonalCore (interaction U) (e n) : Space ι) m = 0 :=
    Classical.byContradiction fun hn => he (diagonalCore_grade (interaction U) n m hn)
  apply hm
  change (dGammaCore A (e n) : Space ι) m + (diagonalCore (interaction U) (e n) : Space ι) m = 0
  rw [h₁, h₂, zero_add]

/-- The closed operator on the occupation Hilbert space. -/
def hamiltonian (A : Matrix ι ι ℂ) (U : ι → ℝ) : Operator ι :=
  maximalAdjoint (matrix Aᴴ U)

theorem closed (A : Matrix ι ι ℂ) (U : ι → ℝ) : (hamiltonian A U).IsClosed :=
  maximal_closed _

theorem dense (A : Matrix ι ι ℂ) (U : ι → ℝ) : (hamiltonian A U).HasDenseDomain :=
  (matrix_pair A U).maximal_dense

theorem closure_matrix (A : Matrix ι ι ℂ) (U : ι → ℝ) :
    (onCore (matrix A U)).closure = hamiltonian A U :=
  (matrix_pair A U).closure_eq (matrix_grade A U)

theorem adjoint (A : Matrix ι ι ℂ) (U : ι → ℝ) :
    (hamiltonian A U).adjoint = hamiltonian Aᴴ U := by
  unfold hamiltonian
  rw [Matrix.conjTranspose_conjTranspose]
  exact (matrix_pair A U).symm.maximal_adjoint (matrix_grade Aᴴ U)

theorem selfAdjoint {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : ι → ℝ) :
    IsSelfAdjoint (hamiltonian A U) := by
  change (hamiltonian A U).adjoint = _
  rw [adjoint, hA.eq]

theorem core_le (A : Matrix ι ι ℂ) (U : ι → ℝ) : core ι ≤ (hamiltonian A U).domain :=
  (matrix_pair A U).le_maximal.1

theorem on_core (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : core ι) :
    hamiltonian A U ⟨x.val, core_le A U x.property⟩ = (matrix A U x : Space ι) :=
  (matrix_pair A U).maximal_apply x

@[simp] theorem matrix_vacuum (A : Matrix ι ι ℂ) (U : ι → ℝ) :
    matrix A U (e 0) = 0 := by simp [matrix_apply]

@[simp] theorem free (A : Matrix ι ι ℂ) :
    hamiltonian A 0 = dGamma A := by
  have he : matrix Aᴴ 0 = dGammaCore Aᴴ := coreOp_ext fun n => by simp [matrix_apply]
  rw [hamiltonian, he, dGamma]

theorem atomic (U : ι → ℝ) :
    hamiltonian 0 U = diagonal (interaction U) := by
  have he : matrix (0 : Matrix ι ι ℂ) U = diagonalCore (interaction U) := by
    refine coreOp_ext fun n => ?_
    simp [matrix_apply, dGammaCore_apply]
  rw [hamiltonian, Matrix.conjTranspose_zero, he, diagonal_eq_maximal]

theorem matrix_row (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι) (n : Occupation ι) :
    row (matrix Aᴴ U) x n = row (dGammaCore Aᴴ) x n + (interaction U n : ℂ) * x n := by
  rw [row, matrix_apply, Submodule.coe_add, inner_add_left, ← diagonalCore_row]
  rfl

theorem domain_iff (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι) :
    x ∈ (hamiltonian A U).domain ↔
      Summable (fun n => ‖row (dGammaCore Aᴴ) x n + (interaction U n : ℂ) * x n‖ ^ 2) := by
  rw [hamiltonian, maximal_domain_iff, mem_two_iff]
  simp only [matrix_row]

theorem coefficients (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : (hamiltonian A U).domain)
    (n : Occupation ι) :
    hamiltonian A U x n = row (dGammaCore Aᴴ) x.val n + (interaction U n : ℂ) * x.val n :=
  (maximal_apply _ x n).trans (matrix_row A U _ n)

theorem sum_graph (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι)
    (ht : x ∈ (dGamma A).domain) (hv : x ∈ (diagonal (interaction U)).domain) :
    (x, dGamma A ⟨x, ht⟩ + diagonal (interaction U) ⟨x, hv⟩) ∈ (hamiltonian A U).graph := by
  let y := dGamma A ⟨x, ht⟩ + diagonal (interaction U) ⟨x, hv⟩
  have he : row (matrix Aᴴ U) x = ⇑y := by
    funext n
    change _ = dGamma A ⟨x, ht⟩ n + diagonal (interaction U) ⟨x, hv⟩ n
    rw [matrix_row, diagonal_apply]
    exact congrArg (· + (interaction U n : ℂ) * x n)
      (maximal_apply (dGammaCore Aᴴ) ⟨x, ht⟩ n).symm
  have hx : x ∈ (hamiltonian A U).domain := by
    rw [hamiltonian, maximal_domain_iff, he]
    exact y.memℓp
  refine (hamiltonian A U).mem_graph_iff.mpr ⟨⟨x, hx⟩, rfl, ?_⟩
  exact lp.ext (funext fun n => (maximal_apply (matrix Aᴴ U) _ n).trans (congrFun he n))

end QM.BoseHubbard
end
