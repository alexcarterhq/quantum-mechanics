module

public import QM.Hubbard.Model

/-!
# Lifting a matrix of coefficients

The same linear construction will be used on site and site-pair
indices, with a different family of operator matrix elements.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {M K : Type*} [Fintype M] [Fintype K]

/-- Matrix elements to operators, linear in the coefficient matrix. -/
def lift (T : K → K → Op M) : Matrix K K ℂ →ₗ[ℂ] Op M where
  toFun A := ∑ p, ∑ q, A p q • T p q
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Matrix.add_apply, _root_.sum_apply, add_apply, smul_apply,
      add_smul, Finset.sum_add_distrib]
  map_smul' z A := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Matrix.smul_apply, _root_.sum_apply, smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.smul_sum, smul_smul]

theorem lift_eq (T : K → K → Op M) (A : Matrix K K ℂ) :
    lift T A = ∑ p, ∑ q, A p q • T p q := rfl

theorem lift_single [DecidableEq K] (T : K → K → Op M) (p q : K) (z : ℂ) :
    lift T (Matrix.single p q z) = z • T p q := by
  apply ContinuousLinearMap.ext
  intro x
  rw [lift_eq]
  simp only [_root_.sum_apply, smul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem lift_adjoint {T : K → K → Op M} (ht : ∀ p q, star (T p q) = T q p)
    (A : Matrix K K ℂ) :
    star (lift T A) = lift T Aᴴ := by
  rw [lift_eq, lift_eq, adjoint_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_smul, ht, Matrix.conjTranspose_apply]

theorem lift_commute {P : Op M} {T : K → K → Op M}
    (ht : ∀ p q, Commute P (T p q)) (A : Matrix K K ℂ) :
    Commute P (lift T A) := by
  rw [lift_eq]
  exact Commute.sum_right _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ => commute_scale (ht i j) _

end QM.Hubbard
end
