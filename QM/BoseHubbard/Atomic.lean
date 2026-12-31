module

public import QM.BoseHubbard.AtomicSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Atomic limit on a finite lattice

The grand Hamiltonian at zero hopping is the unbounded diagonal
operator with energy Σᵢ[u nᵢ(nᵢ−1)/2 − μ nᵢ]. We relate its full
domain to the general Bose–Hubbard model and minimize the energy of
every number state, including states with arbitrarily many particles.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Atomic

variable {ι : Type*} [Fintype ι] {u μ : ℝ} {n : ℕ}

def level (u μ : ℝ) (m : Occupation ι) : ℝ := ∑ i, site u μ (m i)

def filled (ι : Type*) (n : ℕ) : Occupation ι := fun _ => n

def base (ι : Type*) [Fintype ι] (u μ : ℝ) (n : ℕ) : ℝ :=
  level u μ (filled ι n)

theorem base_eq (ι : Type*) [Fintype ι] (u μ : ℝ) (n : ℕ) :
    base ι u μ n = Fintype.card ι * site u μ n := by
  simp [base, level, filled]

def grand (ι : Type*) [Fintype ι] (u μ : ℝ) : Operator ι := diagonal (level u μ)

theorem grand_selfAdjoint (ι : Type*) [Fintype ι] (u μ : ℝ) :
    IsSelfAdjoint (grand ι u μ) := diagonal_selfAdjoint _

theorem level_lower (hu : 0 ≤ u) (hc : Cell u μ n) (m : Occupation ι) :
    base ι u μ n ≤ level u μ m :=
  Finset.sum_le_sum fun _ _ => site_le hu hc _

theorem level_eq_iff (hu : 0 ≤ u) (hc : Cell u μ n) (m : Occupation ι) :
    level u μ m = base ι u μ n ↔ ∀ i, site u μ (m i) = site u μ n := by
  have he : ∀ i ∈ Finset.univ, site u μ (filled ι n i) ≤ site u μ (m i) :=
    fun _ _ => site_le hu hc _
  rw [eq_comm, base, level, level, Finset.sum_eq_sum_iff_of_le he]
  simp [filled, eq_comm]

theorem level_gap (hu : 0 ≤ u) (hc : Cell u μ n) {m : Occupation ι} (hm : m ≠ filled ι n) :
    base ι u μ n + excitation u μ n ≤ level u μ m := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have he : excitation u μ n ≤ ∑ j, (site u μ (m j) - site u μ (filled ι n j)) := by
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => sub_nonneg.mpr (site_le hu hc (m j))) (Finset.mem_univ i))
    exact le_sub_iff_add_le'.mpr (site_gap hu hc hi)
  rw [Finset.sum_sub_distrib] at he
  exact le_sub_iff_add_le'.mp he

theorem level_simple (hu : 0 ≤ u) (hi : Interior u μ n) (m : Occupation ι) :
    level u μ m = base ι u μ n ↔ m = filled ι n := by
  refine ⟨fun he => by_contra fun hm => ?_, by rintro rfl; rfl⟩
  have hb := level_gap hu hi.cell hm
  linarith [excitation_pos hi]

theorem level_boundary (hu : 0 < u) (n : ℕ) (m : Occupation ι) :
    level u (u * n) m = base ι u (u * n) n ↔ ∀ i, m i = n ∨ m i = n + 1 := by
  rw [level_eq_iff hu.le (boundary_cell hu.le n)]
  exact forall_congr' fun _ => boundary_eq hu _ _

/-- Lower bound for the grand energy on the entire operator domain. -/
theorem energy_lower (hu : 0 ≤ u) (hc : Cell u μ n) (x : (grand ι u μ).domain) :
    base ι u μ n * ‖x.val‖ ^ 2 ≤ (⟪x.val, grand ι u μ x⟫_ℂ).re :=
  (energyBasis (level u μ)).lower_bound _ (level_lower hu hc) x

theorem ket_mem (u μ : ℝ) (m : Occupation ι) :
    ket m ∈ (grand ι u μ).domain := diagonal_ket_mem _ _

theorem ket_action (u μ : ℝ) (m : Occupation ι) :
    grand ι u μ ⟨ket m, ket_mem _ _ _⟩ = (level u μ m : ℂ) • ket m :=
  diagonal_ket _ _

theorem filled_eigen (u μ : ℝ) (n : ℕ) :
    grand ι u μ ⟨ket (filled ι n), ket_mem _ _ _⟩ =
      (base ι u μ n : ℂ) • ket (filled ι n) := ket_action _ _ _

section Shift
variable [DecidableEq ι]

def shift (ι : Type*) [DecidableEq ι] (μ : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun _ => ((-μ : ℝ) : ℂ))

theorem hermitian (ι : Type*) [DecidableEq ι] (μ : ℝ) :
    (shift ι μ).IsHermitian := by
  rw [Matrix.IsHermitian, shift, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

/-- Includes the domain of the unbounded operator. -/
theorem hamiltonian_eq (u μ : ℝ) :
    hamiltonian (shift ι μ) (fun _ => u) = grand ι u μ := by
  rw [hamiltonian, (hermitian ι μ).eq, grand, diagonal_eq_maximal]
  apply congrArg maximalAdjoint
  refine coreOp_ext fun m => ?_
  rw [matrix_apply, shift, dGammaCore_diagonal (fun _ => -μ), diagonalCore_e,
    diagonalCore_e, diagonalCore_e, ← add_smul, ← Complex.ofReal_add]
  congr 2
  rw [level, interaction, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [site]; ring

theorem defect_cost (u μ : ℝ) (n k : ℕ) (i : ι) :
    level u μ (Function.update (filled ι n) i k) - base ι u μ n =
      site u μ k - site u μ n := by
  rw [level, base, level, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [filled]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

end Shift

variable [Nonempty ι]

theorem gap_attained (u μ : ℝ) (n : ℕ) :
    ∃ m : Occupation ι, m ≠ filled ι n ∧
      level u μ m = base ι u μ n + excitation u μ n := by
  classical
  obtain ⟨k, hk, he⟩ := excitation_attained u μ n
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨Function.update (filled ι n) i k, fun hh => hk ?_, ?_⟩
  · simpa only [Function.update_self, filled] using congrFun hh i
  linarith [defect_cost u μ n k i]

/-- The interval criterion is necessary even when the test vectors
range over the full domain of the infinite-dimensional Hamiltonian. -/
theorem plateau_iff (hu : 0 ≤ u) :
    (∀ x : (grand ι u μ).domain,
      base ι u μ n * ‖x.val‖ ^ 2 ≤ (⟪x.val, grand ι u μ x⟫_ℂ).re) ↔ Cell u μ n := by
  classical
  refine ⟨fun h => (site_min_iff hu).mp ?_, fun hc => energy_lower hu hc⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro k
  let m := Function.update (filled ι n) i k
  have hm := h ⟨ket m, ket_mem _ _ _⟩
  simp only [ket_action, norm_ket, one_pow, mul_one, inner_smul_right, inner_ket_left,
    ket_apply, ite_true, Complex.ofReal_re] at hm
  have he : level u μ m - base ι u μ n = site u μ k - site u μ n := defect_cost _ _ _ _ _
  linarith

end Atomic

end QM.BoseHubbard
end
