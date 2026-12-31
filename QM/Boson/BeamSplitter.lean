module

public import QM.Boson.Propagation
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A lossless two-mode beam splitter

The real mixing matrix with columns (cos θ, −sin θ) and (sin θ, cos θ)
comes from an explicit self-adjoint Hamiltonian. Here θ = gt and g is an
angular frequency. The signs fix a port-phase convention.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open Complex (I)

section Unique

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
  {h : Hbar} {u : ℝ → ι → ℂ}

/-- A componentwise solution determines the orbital propagator. -/
theorem OrbitalSolution.evolution (hu : OrbitalSolution h A u) (hA : A.IsHermitian)
    (t : ℝ) : orbitalEvolution h A t (u 0) = u t := by
  have h₁ := ((vacuum_solves h A).create hu).evolve hA t
  have h₂ := evolve_prepare hA h t [u 0]
  have he : oneParticle (orbitalEvolution h A t (u 0)) = oneParticle (u t) :=
    Subtype.ext (h₂.symm.trans h₁)
  funext i
  rw [← oneParticle_apply (orbitalEvolution h A t (u 0)) i, he, oneParticle_apply]

end Unique

namespace BeamSplitter

abbrev Mode := Fin 2

/-- The coupling has units of energy. -/
def mixing (h : Hbar) (g : ℝ) : Matrix Mode Mode ℂ :=
  !![0, (h.val : ℂ) * g * I; -((h.val : ℂ) * g * I), 0]

theorem hermitian (h : Hbar) (g : ℝ) : (mixing h g).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixing, Matrix.conjTranspose_apply]

def rotate (θ : ℝ) (u : Mode → ℂ) : Mode → ℂ :=
  ![(Real.cos θ : ℂ) * u 0 + (Real.sin θ : ℂ) * u 1,
    (Real.cos θ : ℂ) * u 1 - (Real.sin θ : ℂ) * u 0]

@[simp] theorem rotate_zero (u : Mode → ℂ) : rotate 0 u = u := by
  funext i
  fin_cases i <;> simp [rotate]

private theorem action (h : Hbar) (g : ℝ) (u : Mode → ℂ) (i : Mode) :
    (-I / (h.val : ℂ)) * (mixing h g).mulVec u i =
      (![ (g : ℂ) * u 1, -(g : ℂ) * u 0] : Mode → ℂ) i := by
  have hn := Complex.ofReal_ne_zero.mpr h.property.ne'
  fin_cases i <;> simp [mixing, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem rotate_solves (h : Hbar) (g : ℝ) (u : Mode → ℂ) :
    OrbitalSolution h (mixing h g) (fun t => rotate (g * t) u) := by
  intro i t
  have hg : HasDerivAt (fun s : ℝ => g * s) g t := by
    simpa using (hasDerivAt_id' t).const_mul g
  have hc := hg.cos.ofReal_comp
  have hs := hg.sin.ofReal_comp
  rw [action]
  fin_cases i
  · refine ((hc.mul_const (u 0)).add (hs.mul_const (u 1))).congr_deriv ?_
    simp [rotate, -Complex.ofReal_sin, -Complex.ofReal_cos]
    ring
  · refine ((hc.mul_const (u 1)).sub (hs.mul_const (u 0))).congr_deriv ?_
    simp [rotate, -Complex.ofReal_sin, -Complex.ofReal_cos]
    ring

theorem orbital (h : Hbar) (g t : ℝ) (u : Mode → ℂ) :
    orbitalEvolution h (mixing h g) t u = rotate (g * t) u := by
  simpa only [mul_zero, rotate_zero] using
    (rotate_solves h g u).evolution (hermitian h g) t

/-- The physical propagator of the unbounded two-mode lift. -/
def evolve (h : Hbar) (g t : ℝ) : Space Mode →L[ℂ] Space Mode :=
  Spectral.evolve (dGamma (mixing h g)) (dGamma_selfAdjoint (hermitian h g)) h t

theorem evolve_preparation (h : Hbar) (g t : ℝ) (l : List (Mode → ℂ)) :
    evolve h g t (prepare l : Space Mode) = (prepare (l.map (rotate (g * t))) : Space Mode) := by
  rw [evolve, evolve_prepare (hermitian h g)]
  have he : orbitalEvolution h (mixing h g) t = rotate (g * t) := funext (orbital h g t)
  rw [he]

end BeamSplitter

end QM.Boson
end
