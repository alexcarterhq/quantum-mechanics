module

public import QM.Hubbard.Embedding
public import QM.Hubbard.Commutator

/-!
# Global spin transformations of arbitrary electronic integrals

The generators Eστ simultaneously act on every site's spin labels.
Their commutators with spin-summed one-body terms vanish. The
two-body terms then follow from normal ordering.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def spinUnit (ι : Type*) [LinearOrder ι] [Fintype ι] (σ τ : Bool) : Observable ι :=
  ∑ p, transfer (label p σ) (label p τ)

theorem spinUnit_star (ι : Type*) [LinearOrder ι] [Fintype ι] (σ τ : Bool) :
    star (spinUnit ι σ τ) = spinUnit ι τ σ := by
  simp only [spinUnit, adjoint_sum, transfer_adjoint]

theorem spinUnit_number (ι : Type*) [LinearOrder ι] [Fintype ι] (σ τ : Bool) :
    Commute (spinUnit ι σ τ) (number (Mode ι)) :=
  (Commute.sum_right _ _ _ fun _ _ => number_transfer _ _).symm

theorem spinUnit_create (σ τ : Bool) (p : ι) (α : Bool) :
    bracket (spinUnit ι σ τ) (create (label p α)) =
      if τ = α then create (label p σ) else 0 := by
  rw [spinUnit, bracket_sum_left, Finset.sum_eq_single p]
  · simp [transfer_create]
  · intro r _ hr
    simp [transfer_create, hr]
  · simp

theorem spinUnit_annihilate (σ τ : Bool) (p : ι) (α : Bool) :
    bracket (spinUnit ι σ τ) (annihilate (label p α)) =
      if σ = α then -annihilate (label p τ) else 0 := by
  rw [spinUnit, bracket_sum_left, Finset.sum_eq_single p]
  · simp [transfer_annihilate]
  · intro r _ hr
    simp [transfer_annihilate, hr]
  · simp

theorem spinUnit_transfer (σ τ : Bool) (p q : ι) (α β : Bool) :
    bracket (spinUnit ι σ τ) (transfer (label p α) (label q β)) =
      (if τ = α then transfer (label p σ) (label q β) else 0) -
      if σ = β then transfer (label p α) (label q τ) else 0 := by
  rw [transfer, bracket_mul_right, spinUnit_create, spinUnit_annihilate]
  by_cases ht : τ = α <;> by_cases hs : σ = β <;>
    simp [ht, hs, mul_neg_op, transfer, sub_eq_add_neg]

theorem spinUnit_bracket (ι : Type*) [LinearOrder ι] [Fintype ι] (σ τ α β : Bool) :
    bracket (spinUnit ι σ τ) (spinUnit ι α β) =
      (if τ = α then spinUnit ι σ β else 0) - if σ = β then spinUnit ι α τ else 0 := by
  unfold spinUnit at *
  rw [bracket_sum_right]
  change ∑ p, bracket (spinUnit ι σ τ) (transfer (label p α) (label p β)) = _
  by_cases ht : τ = α <;> by_cases hs : σ = β <;>
    simp [spinUnit_transfer, ht, hs, Finset.sum_sub_distrib]

theorem spinUnit_line (σ τ : Bool) (p q : ι) :
    Commute (spinUnit ι σ τ) (line p q) := by
  rw [← bracket_eq_zero, line, bracket_sum_right]
  simp only [spinUnit_transfer, Finset.sum_sub_distrib]
  simp

theorem pairLine_ordered (a b : ι × ι) :
    pairLine a b = line a.1 b.1 * line a.2 b.2 -
      if b.1 = a.2 then line a.1 b.2 else 0 := by
  rw [pairLine, line, line, Finset.sum_mul]
  simp only [quartic_ordered, Finset.mul_sum, Finset.sum_sub_distrib, label_eq]
  congr 1
  by_cases h : b.1 = a.2 <;> simp [h, line]

theorem spinUnit_pairLine (σ τ : Bool) (a b : ι × ι) :
    Commute (spinUnit ι σ τ) (pairLine a b) := by
  rw [pairLine_ordered]
  have h₁ := spinUnit_line σ τ a.1 b.1
  have h₂ := spinUnit_line σ τ a.2 b.2
  refine (h₁.mul_right h₂).sub_right ?_
  split
  · exact spinUnit_line _ _ _ _
  exact Commute.zero_right _

theorem spinUnit_electronic (σ τ : Bool) (A : Matrix ι ι ℂ) (V : Integral ι) :
    Commute (spinUnit ι σ τ) (electronic A V) :=
  (lift_commute (spinUnit_line σ τ) A).add_right
    (commute_scale (lift_commute (spinUnit_pairLine σ τ) V) _)

theorem spinUnit_hamiltonian (σ τ : Bool) (G : Bonds ι) (t : Couplings ι) (U : ℝ) :
    Commute (spinUnit ι σ τ) (hamiltonian G t U) := by
  rw [← electronic_eq]
  exact spinUnit_electronic _ _ _ _

theorem spinUnit_grand (σ τ : Bool) (G : Bonds ι) (t : Couplings ι) (U μ : ℝ) :
    Commute (spinUnit ι σ τ) (grand G t U μ) :=
  (spinUnit_hamiltonian σ τ G t U).sub_right (commute_scale (spinUnit_number _ _ _) _)

end QM.Hubbard
end
