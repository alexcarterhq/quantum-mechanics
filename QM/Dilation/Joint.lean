module

public import QM.Dilation.Basic
public import QM.Joint

/-!
# One pointer for two compatible measurements

Pass from the QuantumInfo finite-matrix POVMs to Hilbert-space operators.
The row and column sums of the same sharp joint pointer compress to the
two specified marginals. Only the joint POVM must be given.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation

open ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {D X Y : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]

def ofMatrix (P : POVM X D) : Observable X (EuclideanSpace ℂ D) where
  op x := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D) (P.mats x).mat
  positive x := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Joint.positive P x)
    rw [hB, map_mul, map_star]
    exact star_mul_self_nonneg _
  complete := by rw [← map_sum, Joint.normalized, map_one]

variable {P : POVM X D} {Q : POVM Y D} {J : POVM (X × Y) D}

theorem dilated_marginals (h : Joint.Marginals P Q J) :
    let V := (ofMatrix J).encode
    (∀ x, (adjoint V).comp ((∑ y, test (x, y)).comp V) = (ofMatrix P).op x) ∧
    (∀ y, (adjoint V).comp ((∑ x, test (x, y)).comp V) = (ofMatrix Q).op y) := by
  dsimp only
  constructor
  · intro x
    have hsum : ∑ y, (ofMatrix J).op (x, y) = (ofMatrix P).op x := by
      simp only [ofMatrix, ← map_sum, h.left x]
    rw [← hsum]
    apply ContinuousLinearMap.ext
    intro v
    rw [comp_apply, comp_apply, _root_.sum_apply, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun y _ => (ofMatrix J).naimark.compress_apply (x, y) v
  · intro y
    have hsum : ∑ x, (ofMatrix J).op (x, y) = (ofMatrix Q).op y := by
      simp only [ofMatrix, ← map_sum, h.right y]
    rw [← hsum]
    apply ContinuousLinearMap.ext
    intro v
    rw [comp_apply, comp_apply, _root_.sum_apply, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun x _ => (ofMatrix J).naimark.compress_apply (x, y) v

end QM.Dilation
