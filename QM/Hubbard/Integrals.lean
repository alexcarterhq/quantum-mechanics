module

public import QM.Hubbard.Kernel
import Mathlib.Tactic.Abel

/-!
# The one- and two-electron integral form

This is the spin-independent second-quantized Hamiltonian with
spatial integral arrays A[p,q] and V[(p,q),(r,s)]. We sum over
both spin indices in the quartic term and use the factor 1/2.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def line (p q : ι) : Observable ι :=
  ∑ σ : Bool, transfer (label p σ) (label q σ)

def pairLine (a b : ι × ι) : Observable ι :=
  ∑ σ : Bool, ∑ τ : Bool,
    quartic (label a.1 σ) (label a.2 τ) (label b.1 σ) (label b.2 τ)

theorem line_adjoint (p q : ι) : star (line p q) = line q p := by
  simp only [line, adjoint_sum, transfer_adjoint]

theorem pairLine_adjoint (a b : ι × ι) : star (pairLine a b) = pairLine b a := by
  simp only [pairLine, adjoint_sum, quartic_adjoint]

theorem number_line (p q : ι) : Commute (number (Mode ι)) (line p q) :=
  Commute.sum_right _ _ _ fun _ _ => number_transfer _ _

theorem number_pairLine (a b : ι × ι) : Commute (number (Mode ι)) (pairLine a b) :=
  Commute.sum_right _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => number_quartic _ _ _ _

theorem bond_eq (p q : ι) : bond p q = line p q + line q p := by
  simp only [bond, hopping, line, Fintype.sum_bool, up, down]
  abel

theorem local_pairLine (p : ι) :
    pairLine (p,p) (p,p) = doublon p + doublon p := by
  simp only [pairLine, Fintype.sum_bool, quartic_repeat_left, zero_add, add_zero]
  rw [quartic_density (down_ne_up p p), quartic_density (up_ne_down p p),
    (occupation_commute (down p) (up p)).eq, doublon]

abbrev Integral (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

def electronic (A : Matrix ι ι ℂ) (V : Integral ι) : Observable ι :=
  lift line A + ((1 : ℂ) / 2) • lift pairLine V

theorem electronic_formula (A : Matrix ι ι ℂ) (V : Integral ι) :
    electronic A V =
      (∑ p, ∑ q, A p q • (∑ σ : Bool, transfer (label p σ) (label q σ))) +
      ((1 : ℂ) / 2) • (∑ a : ι × ι, ∑ b : ι × ι,
        V a b • (∑ σ : Bool, ∑ τ : Bool,
          create (label a.1 σ) * create (label a.2 τ) *
            (annihilate (label b.2 τ) * annihilate (label b.1 σ)))) := rfl

theorem electronic_adjoint (A : Matrix ι ι ℂ) (V : Integral ι) :
    star (electronic A V) = electronic Aᴴ Vᴴ := by
  rw [electronic, adjoint_add, lift_adjoint line_adjoint, star_smul,
    lift_adjoint pairLine_adjoint, electronic]
  simp

theorem electronic_selfAdjoint {A : Matrix ι ι ℂ} {V : Integral ι}
    (hA : A.IsHermitian) (hV : V.IsHermitian) :
    IsSelfAdjoint (electronic A V) := by
  rw [isSelfAdjoint_iff, electronic_adjoint, hA.eq, hV.eq]

theorem number_electronic (A : Matrix ι ι ℂ) (V : Integral ι) :
    Commute (number (Mode ι)) (electronic A V) :=
  (lift_commute number_line A).add_right (commute_scale (lift_commute number_pairLine V) _)

theorem electronic_sector_probability {A : Matrix ι ι ℂ} {V : Integral ι}
    (hA : A.IsHermitian) (hV : V.IsHermitian)
    (h : Hbar) (k : Count (Mode ι)) (x : State ι) (s : ℝ) :
    Projective.weight (sector k) (Bounded.evolve h (electronic A V) s x) =
      Projective.weight (sector k) x :=
  sector_probability_conserved h _ (electronic_selfAdjoint hA hV) (number_electronic A V) k x s

end QM.Hubbard
end
