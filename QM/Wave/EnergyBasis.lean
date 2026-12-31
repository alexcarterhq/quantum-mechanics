module

public import Physlib.QuantumMechanics.Hamiltonian.Basic
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.RealAnalytic

/-!
# A Hamiltonian from a complete orthonormal family of stationary states

Start on the algebraic span. Essential self-adjointness gives a unique
self-adjoint extension. Its domain is exactly the vectors whose energy-weighted
coefficients are square summable. This construction also allows repeated levels.
-/

@[expose] public section
noncomputable section

open Filter LinearPMap
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal

namespace QM.Wave

/-- Complete system of modes with real energies, indexed with multiplicity. -/
structure EnergyBasis (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  modes : HilbertBasis ι ℂ H
  level : ι → ℝ

namespace EnergyBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (B : EnergyBasis ι H)

/-- Mode probabilities of a normalized state. For degenerate levels, sum over
all modes with the same energy to obtain the probability of that energy. -/
def probability (ψ : H) (i : ι) : ℝ := ‖B.modes.repr ψ i‖ ^ 2

theorem probability_nonneg (ψ : H) (i : ι) : 0 ≤ B.probability ψ i := sq_nonneg _

theorem probability_hasSum (ψ : H) : HasSum (B.probability ψ) (‖ψ‖ ^ 2) := by
  unfold probability
  simpa only [HilbertBasis.repr_apply_apply] using
    B.modes.hasSum_norm_inner_sq ψ

theorem probability_normalized {ψ : H} (hψ : ‖ψ‖ = 1) :
    HasSum (B.probability ψ) 1 := by
  simpa [hψ] using B.probability_hasSum ψ

theorem probability_mode [DecidableEq ι] (i j : ι) :
    B.probability (B.modes i) j = if j = i then 1 else 0 := by
  rw [probability, HilbertBasis.repr_apply_apply,
    orthonormal_iff_ite.mp B.modes.orthonormal]
  split <;> simp

/-- The operator defined initially on finite superpositions. -/
def core : H →ₗ.[ℂ] H where
  domain := Submodule.span ℂ (Set.range B.modes)
  toFun := (Module.Basis.span B.modes.orthonormal.linearIndependent).constr ℂ
    (fun i => (B.level i : ℂ) • B.modes i)

theorem mode_mem_core (i : ι) : B.modes i ∈ B.core.domain :=
  Submodule.subset_span (Set.mem_range_self i)

theorem core_mode (i : ι) :
    B.core ⟨B.modes i, B.mode_mem_core i⟩ = (B.level i : ℂ) • B.modes i := by
  simpa only [Module.Basis.span_apply] using!
    (Module.Basis.span B.modes.orthonormal.linearIndependent).constr_basis ℂ
      (fun j => (B.level j : ℂ) • B.modes j) i

variable [CompleteSpace H]

/-- A real diagonal on the span of a Hilbert basis is essentially self-adjoint. -/
theorem core_essentiallySelfAdjoint : B.core.IsEssentiallySelfAdjoint :=
  PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.isEssentiallySelfAdjoint_of_hilbertBasis_eigenvectors
    B.modes B.core B.level rfl B.core_mode

/-- Closure of the operator on finite superpositions. -/
def hamiltonian : QuantumMechanics.Hamiltonian H where
  op := B.core.closure
  isSelfAdjoint_op := B.core_essentiallySelfAdjoint

theorem unique_extension {T : H →ₗ.[ℂ] H} (hext : B.core ≤ T) (hT : IsSelfAdjoint T) :
    T = B.hamiltonian.op :=
  B.core_essentiallySelfAdjoint.unique_self_adjoint_extension hext hT

theorem mode_mem_domain (i : ι) : B.modes i ∈ B.hamiltonian.op.domain :=
  B.core.le_closure.1 (B.mode_mem_core i)

theorem hamiltonian_mode (i : ι) :
    B.hamiltonian.op ⟨B.modes i, B.mode_mem_domain i⟩ = (B.level i : ℂ) • B.modes i := by
  exact (LinearPMap.apply_comp_inclusion B.core.le_closure
    ⟨B.modes i, B.mode_mem_core i⟩).symm.trans (B.core_mode i)

/-- In the full operator domain, each coefficient is multiplied by its energy. -/
theorem coefficient (ψ : B.hamiltonian.op.domain) (i : ι) :
    B.modes.repr (B.hamiltonian.op ψ) i = (B.level i : ℂ) * B.modes.repr (ψ : H) i := by
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric B.hamiltonian.isSelfAdjoint_op
    ⟨B.modes i, B.mode_mem_domain i⟩ ψ
  rw [B.hamiltonian_mode, inner_smul_left, Complex.conj_ofReal] at hs
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact hs.symm

/-- Precisely the vectors with a finite second spectral moment are in the domain.
The reverse implication uses convergence in the product space of the graph. -/
theorem mem_domain_iff (ψ : H) :
    ψ ∈ B.hamiltonian.op.domain ↔
      Summable (fun i => ‖(B.level i : ℂ) * B.modes.repr ψ i‖ ^ 2) := by
  constructor
  · intro hψ
    have h := B.modes.summable_norm_inner_sq (B.hamiltonian.op ⟨ψ, hψ⟩)
    simpa only [← HilbertBasis.repr_apply_apply, B.coefficient] using h
  · intro h
    let g := fun i => (B.level i : ℂ) * B.modes.repr ψ i
    have hg : Memℓp g 2 := by
      apply memℓp_gen
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      simpa [g, Real.rpow_natCast] using h
    let y := B.modes.repr.symm ⟨g, hg⟩
    have hy : HasSum (fun i => g i • B.modes i) y :=
      B.modes.hasSum_repr_symm ⟨g, hg⟩
    have hgraph : (ψ, y) ∈ B.core.graph.topologicalClosure := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      refine mem_closure_of_tendsto ((B.modes.hasSum_repr ψ).prodMk hy)
        (Eventually.of_forall fun s => ?_)
      refine Submodule.sum_mem _ fun i _ => ?_
      have hm := B.core.mem_graph
        (B.modes.repr ψ i • (⟨B.modes i, B.mode_mem_core i⟩ : B.core.domain))
      rw [LinearPMap.map_smul, B.core_mode, smul_smul, mul_comm] at hm
      exact hm
    rw [B.core_essentiallySelfAdjoint.isClosable.graph_closure_eq_closure_graph] at hgraph
    exact LinearPMap.mem_domain_of_mem_graph hgraph

/-- The weighted mean energy agrees with the operator expectation on its domain. -/
theorem mean_energy (ψ : B.hamiltonian.op.domain) :
    HasSum (fun i => ((B.level i * B.probability (ψ : H) i : ℝ) : ℂ))
      ⟪(ψ : H), B.hamiltonian.op ψ⟫ := by
  refine (B.modes.hasSum_inner_mul_inner (ψ : H) (B.hamiltonian.op ψ)).congr_fun ?_
  intro i
  rw [← HilbertBasis.repr_apply_apply B.modes (B.hamiltonian.op ψ), B.coefficient,
    ← inner_conj_symm (ψ : H) (B.modes i), ← HilbertBasis.repr_apply_apply,
    probability, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- A lower bound for the levels is a lower bound for the quadratic form on
the operator domain. Normalization is unnecessary. -/
theorem lower_bound (a : ℝ) (ha : ∀ i, a ≤ B.level i)
    (ψ : B.hamiltonian.op.domain) :
    a * ‖(ψ : H)‖ ^ 2 ≤ (⟪(ψ : H), B.hamiltonian.op ψ⟫).re := by
  refine hasSum_le ?_ ((B.probability_hasSum (ψ : H)).mul_left a)
    (Complex.hasSum_re (B.mean_energy ψ))
  intro i
  rw [Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (ha i) (B.probability_nonneg _ i)

/-- Point spectrum of the closed operator. This does not assert that the
spectral set has no additional limit points. -/
theorem eigenvalue_iff (z : ℂ) :
    (∃ ψ : B.hamiltonian.op.domain,
      (ψ : H) ≠ 0 ∧ B.hamiltonian.op ψ = z • (ψ : H)) ↔
      ∃ i, (B.level i : ℂ) = z := by
  constructor
  · rintro ⟨ψ, hne, he⟩
    by_contra hn
    apply hne
    apply B.modes.repr.injective
    rw [_root_.map_zero]
    apply lp.ext
    funext i
    change B.modes.repr (ψ : H) i = 0
    have h := (B.coefficient ψ i).symm
    rw [he, HilbertBasis.repr_apply_apply _ (_ • _), inner_smul_right,
      ← HilbertBasis.repr_apply_apply] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (fun hi => hn ⟨i, hi⟩)
  · rintro ⟨i, rfl⟩
    exact ⟨⟨B.modes i, B.mode_mem_domain i⟩,
      B.modes.orthonormal.ne_zero i, B.hamiltonian_mode i⟩

/-- In the absence of repeated levels, every stationary vector is a multiple
of its designated basis vector. -/
theorem eigenspace_simple (hinj : Function.Injective B.level) (i : ι)
    (ψ : B.hamiltonian.op.domain)
    (he : B.hamiltonian.op ψ = (B.level i : ℂ) • (ψ : H)) :
    (ψ : H) = B.modes.repr (ψ : H) i • B.modes i := by
  classical
  apply B.modes.repr.injective
  apply lp.ext
  funext j
  rw [HilbertBasis.repr_apply_apply _ (_ • _), inner_smul_right,
    orthonormal_iff_ite.mp B.modes.orthonormal]
  by_cases hji : j = i
  · simp [hji]
  rw [ite_eq_right hji, mul_zero]
  have h := (B.coefficient ψ j).symm
  rw [he, HilbertBasis.repr_apply_apply _ (_ • _), inner_smul_right,
    ← HilbertBasis.repr_apply_apply] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left
    (fun heq => hji (hinj (Complex.ofReal_injective heq)))

end EnergyBasis
end QM.Wave
