module

public import QM.Boson.Conservation
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Propagation of finite bosonic preparations

For a quadratic number-conserving Hamiltonian, an arbitrary finite list of
occupied orbitals evolves by transporting each orbital with the one-body
propagator. Repeated orbitals are allowed. The product rule is proved on
finite superpositions, without differentiating through an unbounded map.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def orbitalEvolution (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ) (u : ι → ℂ) : ι → ℂ :=
  (Bounded.evolve h (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) t (WithLp.toLp 2 u)).ofLp

@[simp] theorem orbitalEvolution_zero (h : Hbar) (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    orbitalEvolution h A 0 u = u := by
  rw [orbitalEvolution, Bounded.evolve_zero]
  rfl

/-- The component equations for a moving one-body orbital. -/
def OrbitalSolution (h : Hbar) (A : Matrix ι ι ℂ) (u : ℝ → ι → ℂ) : Prop :=
  ∀ i t, HasDerivAt (fun s => u s i)
    ((-Complex.I / (h.val : ℂ)) * A.mulVec (u t) i) t

theorem orbitalEvolution_solves (h : Hbar) (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    OrbitalSolution h A (fun t => orbitalEvolution h A t u) := by
  intro i t
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  exact ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (Bounded.evolve_solves h L (WithLp.toLp 2 u) t)

/-- A finite-particle path for which every fixed algebraic image is
differentiable. This stronger induction statement is proved below for
the actual preparations. -/
def CoreSolution (h : Hbar) (A : Matrix ι ι ℂ) (x : ℝ → core ι) : Prop :=
  ∀ (F : core ι →ₗ[ℂ] Space ι) (t : ℝ), HasDerivAt (fun s => F (x s))
    ((-Complex.I / (h.val : ℂ)) • F (dGammaCore A (x t))) t

theorem vacuum_solves (h : Hbar) (A : Matrix ι ι ℂ) :
    CoreSolution h A (fun _ => e 0) := by
  intro F t
  rw [dGammaCore_vacuum, map_zero, smul_zero]
  exact hasDerivAt_const _ _

variable {h : Hbar} {A : Matrix ι ι ℂ} {x : ℝ → core ι} {u : ℝ → ι → ℂ}

/-- Product rule in the algebraic domain. To differentiate F∘aᵢ†∘x
we use the induction hypothesis with the linear map F∘aᵢ†. -/
theorem CoreSolution.create (hx : CoreSolution h A x) (hu : OrbitalSolution h A u) :
    CoreSolution h A (fun s => creator (u s) (x s)) := by
  intro F t
  have hc (i : ι) : HasDerivAt (fun s => F (cre i (x s)))
      ((-Complex.I / (h.val : ℂ)) • F (cre i (dGammaCore A (x t)))) t :=
    hx (F.comp (cre i)) t
  rw [dGamma_creator, map_add, smul_add]
  simp only [creator_apply, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum (A := fun i s => u s i • F (cre i (x s)))
  intro i _
  rw [smul_comm (-Complex.I / (h.val : ℂ)) (u t i), smul_smul (-Complex.I / (h.val : ℂ))]
  exact (hu i t).smul (hc i)

/-- A core path as above solves the strong equation for the actual closed lift. -/
theorem CoreSolution.strong (hx : CoreSolution h A x) :
    Spectral.IsSolution h (dGamma A) (fun t => (x t : Space ι)) := by
  refine ⟨fun t => core_le_dGamma A (x t).property, fun t => ?_⟩
  rw [dGamma_on_core]
  exact hx (core ι).subtype t

theorem CoreSolution.evolve (hx : CoreSolution h A x) (hA : A.IsHermitian) (t : ℝ) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (x 0 : Space ι) =
      (x t : Space ι) := by
  let y : (dGamma A).domain := ⟨_, core_le_dGamma A (x 0).property⟩
  have he : Spectral.IsSolution h (dGamma A)
      (fun s => Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h s (x 0 : Space ι)) :=
    ⟨Spectral.preserves_domain _ _ h y, Spectral.derivative _ _ h y⟩
  exact congrFun (Spectral.solution_unique h _
    (LinearPMap.IsSelfAdjoint.isSymmetric (dGamma_selfAdjoint hA)) he hx.strong
    (by simp)) t

/-- The generally unnormalized ordered creation product on vacuum. -/
def prepare : List (ι → ℂ) → core ι
  | [] => e 0
  | v :: l => creator v (prepare l)

theorem prepare_solves (h : Hbar) (A : Matrix ι ι ℂ) (l : List (ι → ℂ)) :
    CoreSolution h A (fun t => prepare (l.map (orbitalEvolution h A t))) := by
  induction l with
  | nil => exact vacuum_solves h A
  | cons v l ih => exact ih.create (orbitalEvolution_solves h A v)

/-- The spectral group transports each orbital independently, including
arbitrarily many repeated copies of the same one-body state. -/
theorem evolve_prepare (hA : A.IsHermitian) (h : Hbar) (t : ℝ) (l : List (ι → ℂ)) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (prepare l : Space ι) =
      (prepare (l.map (orbitalEvolution h A t)) : Space ι) := by
  have he : orbitalEvolution h A 0 = id := funext (orbitalEvolution_zero h A)
  simpa only [he, List.map_id] using (prepare_solves h A l).evolve hA t

theorem evolve_vacuum (hA : A.IsHermitian) (h : Hbar) (t : ℝ) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (vacuum ι) = vacuum ι := by
  simpa only [coe_e, vacuum] using (vacuum_solves h A).evolve hA t

end QM.Boson
end
