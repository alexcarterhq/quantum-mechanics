module

public import QM.Thermal.EnergyShift
public import QM.Fermion.OneBody
import Mathlib.Tactic.Ring

/-!
# Free fermions on finite ordered modes

The one-particle matrix A can include hopping. Its Fock-space lift is the
differential second quantization from QM.Fermion. In an eigenmode, the
creator has definite energy shift and the CAR fix its thermal occupation.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal.Fermi

open Fermion
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

abbrev asMatrix : Op ι ≃⋆ₐ[ℂ] Matrix (Finset ι) (Finset ι) ℂ :=
  (Matrix.toEuclideanCLM (n := Finset ι) (𝕜 := ℂ)).symm

def liftHamiltonian (A : HermitianMat ι ℂ) : HermitianMat (Finset ι) ℂ :=
  ⟨asMatrix (dGamma A.mat), by
    have ha : IsSelfAdjoint A.mat := A.H
    exact (dGamma_selfAdjoint ha).map asMatrix⟩

theorem lift_matrix (A : HermitianMat ι ℂ) :
    (liftHamiltonian A).mat = asMatrix (dGamma A.mat) := rfl

theorem lift_identity :
    (liftHamiltonian (1 : HermitianMat ι ℂ)).mat = asMatrix (number ι) := by
  rw [lift_matrix, HermitianMat.mat_one, dGamma_identity]

/-- Chemical potential μ carries energy units. -/
def shifted (A : HermitianMat ι ℂ) (μ : ℝ) : HermitianMat ι ℂ := A - μ • 1

theorem lift_shifted (A : HermitianMat ι ℂ) (μ : ℝ) :
    liftHamiltonian (shifted A μ) = liftHamiltonian A - μ • liftHamiltonian 1 := by
  have he : dGamma (shifted A μ).mat = dGamma A.mat - (μ : ℂ) • dGamma (1 : Matrix ι ι ℂ) := by
    rw [shifted, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
    apply ContinuousLinearMap.ext
    intro ψ
    rw [sub_apply, smul_apply]
    simp only [dGamma_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
      Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  apply HermitianMat.ext
  rw [lift_matrix, he, map_sub, map_smul, HermitianMat.mat_sub, HermitianMat.mat_smul,
    lift_matrix, lift_matrix, HermitianMat.mat_one, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal]

theorem creator_add (u v : ι → ℂ) : creator (u + v) = creator u + creator v := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [add_apply]
  simp only [creator_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem creator_smul (c : ℂ) (u : ι → ℂ) : creator (c • u) = c • creator u := by
  simp only [creator, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem raises_creator (A : HermitianMat ι ℂ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) :
    Raises (liftHamiltonian A) (asMatrix (creator u)) E := by
  have he : dGamma A.mat * creator u = creator u * dGamma A.mat + (E : ℂ) • creator u := by
    apply ContinuousLinearMap.ext
    intro ψ
    rw [mul_apply_eq_comp, dGamma_creator, hu, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, creator_smul]
    rfl
  rw [Raises, lift_matrix, ← map_mul, he, map_add, map_mul, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]

theorem matrix_car (u v : ι → ℂ) :
    asMatrix (creator u) * asMatrix (annihilator v) +
      asMatrix (annihilator v) * asMatrix (creator u) =
      (∑ i, conj (v i) * u i) • (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
  have he : creator u * annihilator v + annihilator v * creator u =
      (∑ i, conj (v i) * u i) • (1 : Op ι) := by
    rw [add_comm]
    exact ContinuousLinearMap.ext fun ψ => orbital_car v u ψ
  rw [← map_mul, ← map_mul, ← map_add, he, map_smul, map_one]

def correlation (A : HermitianMat ι ℂ) (β : ℝ) (u v : ι → ℂ) : ℂ :=
  ((gibbs (liftHamiltonian A) β).M.mat * asMatrix (creator u * annihilator v)).trace

theorem correlation_eigenmode (A : HermitianMat ι ℂ) (β : ℝ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) (v : ι → ℂ) :
    correlation A β u v = (fermiDirac β E : ℂ) * (∑ i, conj (v i) * u i) := by
  rw [correlation, map_mul]
  exact fermionic_balance (raises_creator A hu) (matrix_car u v) β

theorem occupation_eigenmode (A : HermitianMat ι ℂ) (β : ℝ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) (hn : ∑ i, conj (u i) * u i = 1) :
    correlation A β u u = (fermiDirac β E : ℂ) := by
  rw [correlation_eigenmode A β hu u, hn, mul_one]

theorem shifted_eigenmode (A : HermitianMat ι ℂ) (μ : ℝ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) :
    (shifted A μ).mat.mulVec u = (E - μ) • u := by
  rw [shifted, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, sub_smul]

theorem grand_occupation (A : HermitianMat ι ℂ) (β μ : ℝ) {u : ι → ℂ} {E : ℝ}
    (hu : A.mat.mulVec u = E • u) (hn : ∑ i, conj (u i) * u i = 1) :
    correlation (shifted A μ) β u u = (1 / (1 + Real.exp (β * (E - μ))) : ℝ) :=
  occupation_eigenmode _ β (shifted_eigenmode A μ hu) hn

end QM.Thermal.Fermi
end
