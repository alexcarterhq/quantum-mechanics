module

public import QM.BoseHubbard.Model

/-!
# Exact, finite number sectors

On ordered k-tuples the interaction multiplies by the energy of the
occupation profile. The sum of this diagonal with the tensor sum of A
is the k-body Hamiltonian. The block equations characterize the full
closed graph, not just its restriction to bounded particle count.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

def potential (U : ι → ℝ) (k : ℕ) : Ordered ι k →ₗ[ℂ] Ordered ι k where
  toFun ψ := WithLp.toLp 2 fun p => (interaction U (occupancy p) : ℂ) * ψ p
  map_add' ψ φ := by ext p; exact mul_add _ _ _
  map_smul' c ψ := by ext p; exact mul_left_comm _ _ _

theorem potential_apply (U : ι → ℝ) (ψ : Ordered ι k) (p : Fin k → ι) :
    potential U k ψ p = (interaction U (occupancy p) : ℂ) * ψ p := rfl

theorem potential_symmetric (U : ι → ℝ) (ψ : symmetricSector ι k) :
    potential U k ψ.val ∈ symmetricSector ι k := by
  intro p σ
  rw [potential_apply, potential_apply,
    ← (occupancy_permutation _ _).mpr ⟨σ, rfl⟩, ψ.property p σ]

/-- Hopping on the k slots plus all on-site pairs. -/
def block (A : Matrix ι ι ℂ) (U : ι → ℝ) (k : ℕ) : Ordered ι k →ₗ[ℂ] Ordered ι k :=
  tensorSum A k + potential U k

theorem block_apply (A : Matrix ι ι ℂ) (U : ι → ℝ) (ψ : Ordered ι k) (p : Fin k → ι) :
    block A U k ψ p = (∑ i, ∑ j, A (p i) j * ψ (Function.update p i j)) +
      (interaction U (occupancy p) : ℂ) * ψ p := by
  change tensorSum A k ψ p + potential U k ψ p = _
  rw [tensorSum_apply, potential_apply]

theorem block_symmetric (A : Matrix ι ι ℂ) (U : ι → ℝ) (ψ : symmetricSector ι k) :
    block A U k ψ.val ∈ symmetricSector ι k :=
  (symmetricSector ι k).add_mem (tensorSum_symmetric A ψ) (potential_symmetric U ψ)

theorem tensorSum_row (A : Matrix ι ι ℂ) (x : Space ι) (p : Fin k → ι) :
    tensorSum A k (coordinates ι k x) p =
      factor k (occupancy p) * row (dGammaCore Aᴴ) x (occupancy p) := by
  rw [row_from_sector, grade_occupancy]
  have he := coordinates_pack (tensorSum_symmetric A
    (⟨coordinates ι k x, coordinates_mem x⟩ : symmetricSector ι k))
  exact congrArg (fun ψ : Ordered ι k => ψ p) he.symm

theorem block_row (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι) (p : Fin k → ι) :
    block A U k (coordinates ι k x) p =
      factor k (occupancy p) * row (matrix Aᴴ U) x (occupancy p) := by
  change tensorSum A k (coordinates ι k x) p + potential U k (coordinates ι k x) p = _
  rw [tensorSum_row, potential_apply, coordinates_apply, matrix_row, mul_add,
    mul_left_comm (interaction U (occupancy p) : ℂ)]

theorem row_from_block (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι)
    {n : Occupation ι} (hn : grade n = k) :
    row (matrix Aᴴ U) x n = pack (block A U k (coordinates ι k x)) n := by
  obtain ⟨p, rfl⟩ := exists_occupancy n hn
  have he := coordinates_pack (block_symmetric A U
    (⟨coordinates ι k x, coordinates_mem x⟩ : symmetricSector ι k))
  apply mul_left_cancel₀ (factor_ne_zero k (occupancy p))
  rw [← block_row]
  exact congrArg (fun ψ : Ordered ι k => ψ p) he.symm

theorem block_norm (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι) (k : ℕ) :
    ∑ n ∈ Finset.univ.piAntidiag k, ‖row (matrix Aᴴ U) x n‖ ^ 2 =
      ‖block A U k (coordinates ι k x)‖ ^ 2 := by
  have hs := block_symmetric A U (⟨coordinates ι k x, coordinates_mem x⟩ : symmetricSector ι k)
  refine Eq.trans ?_ (packed_block_norm hs)
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [row_from_block A U x (n := n) (k := k) (Finset.mem_piAntidiag.mp hn).1]

/-- Domain of the closed sum for arbitrary real on-site coefficients. -/
theorem domain_blocks (A : Matrix ι ι ℂ) (U : ι → ℝ) (x : Space ι) :
    x ∈ (hamiltonian A U).domain ↔
      Summable (fun k : ℕ => ‖block A U k (coordinates ι k x)‖ ^ 2) := by
  rw [hamiltonian, maximal_domain_iff, mem_two_iff, summable_by_grade (fun _ => sq_nonneg _)]
  simp only [block_norm]

theorem coordinates_action (A : Matrix ι ι ℂ) (U : ι → ℝ)
    (x : (hamiltonian A U).domain) (k : ℕ) :
    coordinates ι k (hamiltonian A U x) = block A U k (coordinates ι k x.val) := by
  ext p
  rw [coordinates_apply, block_row]
  exact congrArg (factor k (occupancy p) * ·) (maximal_apply (matrix Aᴴ U) x _)

theorem graph_blocks (A : Matrix ι ι ℂ) (U : ι → ℝ) (x y : Space ι) :
    (x,y) ∈ (hamiltonian A U).graph ↔
      ∀ k : ℕ, coordinates ι k y = block A U k (coordinates ι k x) := by
  constructor
  · intro h k
    obtain ⟨v, hv, he⟩ := (hamiltonian A U).mem_graph_iff.mp h
    change v.val = x at hv
    change hamiltonian A U v = y at he
    rw [← hv, ← he, coordinates_action]
  intro h
  have hx : x ∈ (hamiltonian A U).domain := by
    rw [domain_blocks]
    simp only [← h]
    exact (coordinates_parseval y).summable
  refine (hamiltonian A U).mem_graph_iff.mpr ⟨⟨x, hx⟩, rfl, ?_⟩
  apply (fockEquivalence ι).injective
  apply lp.ext
  funext k
  exact Subtype.ext ((coordinates_action A U ⟨x, hx⟩ k).trans (h k).symm)

/-- Sector invariance on the actual operator domain. -/
theorem sector_invariant (A : Matrix ι ι ℂ) (U : ι → ℝ)
    (x : (hamiltonian A U).domain) (hx : x.val ∈ sector ι k) :
    hamiltonian A U x ∈ sector ι k := by
  obtain ⟨_, he⟩ := (matrix_grade Aᴴ U).event_graph (measurableSet_singleton (k : ℝ)) x
  rw [sector_projection]
  exact he.symm.trans (congrArg (hamiltonian A U) (Subtype.ext ((sector_projection _).mp hx)))

end QM.BoseHubbard
end
