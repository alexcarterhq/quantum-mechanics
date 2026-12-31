module

public import QM.Thermal.Fermi
import Mathlib.Tactic.Ring

/-!
# The one-particle density matrix of the free Fermi gas

In the site basis the (i,j) entry equals the mixed-state expectation of
a†ⱼ aᵢ. The full one-particle density matrix is the Fermi–Dirac function
of the one-body Hamiltonian. Its trace is the mean particle number.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal.Fermi

open Fermion
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace RealInnerProductSpace

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def kernel (A : HermitianMat ι ℂ) (β : ℝ) : HermitianMat ι ℂ := A.cfc (fermiDirac β)

def creationPairing (A : HermitianMat ι ℂ) (β : ℝ) (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] ℂ where
  toFun u := correlation A β u.ofLp v.ofLp
  map_add' := by
    intro u w
    rw [WithLp.ofLp_add, correlation, creator_add, add_mul, map_add,
      Matrix.mul_add, Matrix.trace_add]
    rfl
  map_smul' := by
    intro c u
    rw [WithLp.ofLp_smul, correlation, creator_smul, smul_mul_assoc,
      map_smul, Matrix.mul_smul, Matrix.trace_smul]
    rfl

theorem kernel_action (A : HermitianMat ι ℂ) (β : ℝ) (u : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (kernel A β).mat u =
      ∑ i, (fermiDirac β (level A i) : ℂ) •
        ⟪A.H.eigenvectorBasis i, u⟫_ℂ • A.H.eigenvectorBasis i := by
  apply WithLp.ofLp_injective
  exact A.cfc_mulVec_expansion (fermiDirac β) u

theorem pairing_eigenvector (A : HermitianMat ι ℂ) (β : ℝ) (v : EuclideanSpace ℂ ι) (i : ι) :
    creationPairing A β v (A.H.eigenvectorBasis i) =
      (fermiDirac β (level A i) : ℂ) * ⟪v, A.H.eigenvectorBasis i⟫_ℂ := by
  change correlation A β (A.H.eigenvectorBasis i).ofLp v.ofLp = _
  rw [correlation_eigenmode A β (A.H.mulVec_eigenvectorBasis i), EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem correlation_kernel (A : HermitianMat ι ℂ) (β : ℝ) (u v : EuclideanSpace ℂ ι) :
    correlation A β u.ofLp v.ofLp =
      ⟪v, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (kernel A β).mat u⟫_ℂ := by
  change creationPairing A β v u = _
  conv_lhs => rw [← A.H.eigenvectorBasis.sum_repr' u, map_sum]
  rw [kernel_action, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, pairing_eigenvector, inner_smul_right, inner_smul_right, smul_eq_mul,
    mul_left_comm]

theorem annihilator_single (i : ι) : annihilator (Pi.single i 1) = annihilate i := by
  rw [← creator_adjoint, creator_single, star_create]

theorem transfer_average (A : HermitianMat ι ℂ) (β : ℝ) (i j : ι) :
    ((gibbs (liftHamiltonian A) β).M.mat * asMatrix (transfer j i)).trace =
      (kernel A β).mat i j := by
  have h := correlation_kernel A β (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.ofLp_toEuclideanCLM] at h
  change correlation A β (Pi.single j 1) (Pi.single i 1) =
    (kernel A β).mat.mulVec (Pi.single j 1) i at h
  rw [correlation, creator_single, annihilator_single, Matrix.mulVec_single_one] at h
  exact h

theorem lifted_average (A B : HermitianMat ι ℂ) (β : ℝ) :
    (gibbs (liftHamiltonian A) β).exp_val (liftHamiltonian B) = ⟪B, kernel A β⟫_ℝ := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  rw [lift_matrix, dGamma]
  simp only [map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, transfer_average]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

theorem mean_number (A : HermitianMat ι ℂ) (β : ℝ) :
    (gibbs (liftHamiltonian A) β).exp_val (liftHamiltonian 1) =
      ∑ i, fermiDirac β (level A i) := by
  rw [lifted_average, HermitianMat.one_inner, kernel, HermitianMat.trace_cfc_eq]

theorem mean_energy (A : HermitianMat ι ℂ) (β : ℝ) :
    internalEnergy (liftHamiltonian A) β =
      ∑ i, level A i * fermiDirac β (level A i) := by
  rw [internalEnergy, lifted_average]
  have h := inner_cfc_same A id (fermiDirac β)
  rw [HermitianMat.cfc_id, HermitianMat.trace_cfc_eq] at h
  exact h

theorem shifted_kernel (A : HermitianMat ι ℂ) (β μ : ℝ) :
    kernel (shifted A μ) β = A.cfc (fun E => fermiDirac β (E - μ)) := by
  have he : A.cfc (fun E => E - μ) = shifted A μ := by
    rw [HermitianMat.cfc_sub_apply A (fun x => x) (fun _ => μ), HermitianMat.cfc_id',
      HermitianMat.cfc_const]
    rfl
  rw [kernel, ← he, ← HermitianMat.cfc_comp_apply]

theorem grand_mean_number (A : HermitianMat ι ℂ) (β μ : ℝ) :
    (gibbs (liftHamiltonian (shifted A μ)) β).exp_val (liftHamiltonian 1) =
      ∑ i, fermiDirac β (level A i - μ) := by
  rw [lifted_average, HermitianMat.one_inner, shifted_kernel, HermitianMat.trace_cfc_eq]

theorem grand_mean_energy (A : HermitianMat ι ℂ) (β μ : ℝ) :
    (gibbs (liftHamiltonian (shifted A μ)) β).exp_val (liftHamiltonian A) =
      ∑ i, level A i * fermiDirac β (level A i - μ) := by
  rw [lifted_average, shifted_kernel]
  have h := inner_cfc_same A id (fun E => fermiDirac β (E - μ))
  rw [HermitianMat.cfc_id, HermitianMat.trace_cfc_eq] at h
  exact h

end QM.Thermal.Fermi
end
