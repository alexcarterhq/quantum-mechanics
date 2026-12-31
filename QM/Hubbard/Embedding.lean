module

public import QM.Hubbard.Integrals
import Mathlib.Tactic.Module

/-!
# Recovering the Hubbard Hamiltonian from integral arrays

The two nonzero spin choices on an occupied pair contribute equally.
They cancel the 1/2 in the general interaction. The hopping term is
also the differential second quantization of an explicit matrix on
spin orbitals.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def hoppingMatrix (G : Bonds ι) (t : Couplings ι) : Matrix ι ι ℂ :=
  ∑ e ∈ G, (Matrix.single e.1 e.2 (-(t e : ℂ)) + Matrix.single e.2 e.1 (-(t e : ℂ)))

def onsiteMatrix (ι : Type*) [LinearOrder ι] [Fintype ι] (U : ℝ) : Integral ι :=
  ∑ p : ι, Matrix.single (p,p) (p,p) (U : ℂ)

def spinMatrix (A : Matrix ι ι ℂ) : Matrix (Mode ι) (Mode ι) ℂ :=
  ∑ p, ∑ q, ∑ σ : Bool, Matrix.single (label p σ) (label q σ) (A p q)

theorem dGamma_spinMatrix (A : Matrix ι ι ℂ) :
    dGamma (spinMatrix A) = lift line A := by
  change lift transfer (spinMatrix A) = _
  rw [spinMatrix, lift_eq line]
  simp only [map_sum, lift_single, line, Finset.smul_sum]

theorem spinMatrix_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsSelfAdjoint (spinMatrix A) := by
  rw [isSelfAdjoint_iff]
  apply dGamma_injective
  rw [← dGamma_adjoint, dGamma_spinMatrix, lift_adjoint line_adjoint, hA.eq]

variable (G : Bonds ι) (t : Couplings ι) (U : ℝ)

omit [Fintype ι] in
theorem hoppingMatrix_hermitian : (hoppingMatrix G t).IsHermitian := by
  rw [Matrix.IsHermitian, hoppingMatrix, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_neg, Complex.star_def, Complex.conj_ofReal, add_comm]

theorem onsiteMatrix_hermitian (ι : Type*) [LinearOrder ι] [Fintype ι] :
    (onsiteMatrix ι U).IsHermitian := by
  rw [Matrix.IsHermitian, onsiteMatrix, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_single, Complex.star_def, Complex.conj_ofReal]

theorem lift_hopping : lift line (hoppingMatrix G t) = kinetic G t := by
  rw [hoppingMatrix, map_sum, kinetic]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_add, lift_single, lift_single, bond_eq, smul_add]

theorem lift_onsite (ι : Type*) [LinearOrder ι] [Fintype ι] :
    ((1 : ℂ) / 2) • lift pairLine (onsiteMatrix ι U) = (U : ℂ) • interaction ι := by
  rw [onsiteMatrix, map_sum, interaction, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lift_single, local_pairLine]
  apply ContinuousLinearMap.ext
  intro x
  simp only [smul_apply, add_apply]
  module

/-- Exact specialization of the electronic Hamiltonian to the lattice. -/
theorem electronic_eq : electronic (hoppingMatrix G t) (onsiteMatrix ι U) =
    hamiltonian G t U := by
  rw [electronic, lift_hopping, lift_onsite, hamiltonian]

theorem kinetic_dGamma : kinetic G t = dGamma (spinMatrix (hoppingMatrix G t)) := by
  rw [dGamma_spinMatrix, lift_hopping]

theorem free_slater (h : Hbar) (s : ℝ) {n : ℕ} (v : Fin n → Mode ι → ℂ) :
    Bounded.evolve h (hamiltonian G t 0) s (slater v) =
      slater (fun j => orbitalEvolution h (spinMatrix (hoppingMatrix G t)) s (v j)) := by
  rw [free, kinetic_dGamma, evolve_slater]

theorem free_transition (h : Hbar) (s : ℝ) {n : ℕ} {p q : Fin n → Mode ι}
    (hp : StrictMono p) (hq : StrictMono q) :
    Bounded.evolve h (hamiltonian G t 0) s (ket (sites p)) (sites q) =
      (transitionBlock h (spinMatrix (hoppingMatrix G t)) s q p).det := by
  rw [free, kinetic_dGamma, transition_amplitude _ _ _ hp hq]

end QM.Hubbard
end
