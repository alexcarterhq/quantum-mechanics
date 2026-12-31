module

public import QM.Hubbard.Pair

/-!
# Spin labels and double occupation

The order is site first, then up before down at a given site. The
on-site interaction measures exactly the event that both spin modes
are occupied. Each site contributes either zero or one pair.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

abbrev Mode (ι : Type*) := ι ×ₗ Bool

abbrev State (ι : Type*) [Fintype ι] := Space (Mode ι)
abbrev Observable (ι : Type*) [Fintype ι] := Op (Mode ι)

variable {ι : Type*}

def label (p : ι) (σ : Bool) : Mode ι := toLex (p, σ)
abbrev up (p : ι) : Mode ι := label p false
abbrev down (p : ι) : Mode ι := label p true

@[simp] theorem label_eq {p q : ι} {σ τ : Bool} :
    label p σ = label q τ ↔ p = q ∧ σ = τ := by
  simp [label]

@[simp] theorem up_ne_down (p q : ι) : up p ≠ down q := by simp [up, down]

@[simp] theorem down_ne_up (p q : ι) : down p ≠ up q := (up_ne_down q p).symm

theorem dimension (ι : Type*) [Fintype ι] :
    Module.finrank ℂ (State ι) = 4 ^ Fintype.card ι := by
  rw [Fermion.dimension, Fintype.card_congr (ofLex : Mode ι ≃ ι × Bool),
    Fintype.card_prod, Fintype.card_bool, Nat.mul_comm, pow_mul]
  rfl

variable [LinearOrder ι] [Fintype ι]

/-- Projection onto double occupancy at p. -/
def doublon (p : ι) : Observable ι := occupation (up p) * occupation (down p)

theorem doublon_projection (p : ι) : IsStarProjection (doublon p) :=
  (occupation_projection _).mul (occupation_projection _) (occupation_commute _ _)

theorem doublon_quartic (p : ι) :
    doublon p = quartic (up p) (down p) (up p) (down p) :=
  (quartic_density (up_ne_down p p)).symm

theorem doublon_ket (p : ι) (s : Finset (Mode ι)) :
    doublon p (ket s) = if up p ∈ s ∧ down p ∈ s then ket s else 0 := by
  rw [doublon, mul_apply_eq_comp, occupation_ket]
  by_cases h : down p ∈ s <;> simp [h, occupation_ket]

theorem doublon_apply (p : ι) (x : State ι) (s : Finset (Mode ι)) :
    doublon p x s = if up p ∈ s ∧ down p ∈ s then x s else 0 := by
  rw [doublon, mul_apply_eq_comp, occupation_apply, occupation_apply]
  by_cases h : up p ∈ s <;> simp [h]

theorem doublon_weight (p : ι) (x : State ι) :
    Projective.weight (doublon p) x =
      ∑ s : Finset (Mode ι), if up p ∈ s ∧ down p ∈ s then ‖x s‖ ^ 2 else 0 := by
  rw [Projective.weight, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [doublon_apply]
  split <;> simp

theorem number_doublon (p : ι) : Commute (number (Mode ι)) (doublon p) := by
  rw [doublon_quartic]
  exact number_quartic _ _ _ _

/-- Number of doubly occupied sites as a configuration statistic. -/
def pairs (s : Finset (Mode ι)) : ℕ :=
  (Finset.univ.filter fun p => up p ∈ s ∧ down p ∈ s).card

/-- Interaction in units of the energy of one on-site pair. -/
def interaction (ι : Type*) [LinearOrder ι] [Fintype ι] : Observable ι :=
  ∑ p : ι, doublon p

theorem interaction_ket (s : Finset (Mode ι)) :
    interaction ι (ket s) = (pairs s : ℂ) • ket s := by
  rw [interaction, _root_.sum_apply]
  have he : (pairs s : ℂ) =
      ∑ p : ι, if up p ∈ s ∧ down p ∈ s then (1 : ℂ) else 0 := by
    rw [Finset.sum_boole, pairs]
  rw [he, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [doublon_ket]
  split <;> simp

theorem interaction_diagonal (ι : Type*) [LinearOrder ι] [Fintype ι] :
    interaction ι = diagonal (fun s => (pairs s : ℝ)) := by
  refine op_ext fun s => ?_
  rw [interaction_ket, diagonal_ket, Complex.ofReal_natCast]

theorem interaction_selfAdjoint (ι : Type*) [LinearOrder ι] [Fintype ι] :
    IsSelfAdjoint (interaction ι) := by
  rw [interaction_diagonal]
  exact diagonal_selfAdjoint _

theorem number_interaction (ι : Type*) [LinearOrder ι] [Fintype ι] :
    Commute (number (Mode ι)) (interaction ι) :=
  Commute.sum_right _ _ _ fun p _ => number_doublon p

theorem interaction_mean (x : State ι) :
    ⟪x, interaction ι x⟫_ℂ = ((∑ p, Projective.weight (doublon p) x : ℝ) : ℂ) := by
  rw [interaction, _root_.sum_apply, inner_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p _ => Projective.expectation (doublon_projection p) x

theorem interaction_empty {s : Finset (Mode ι)}
    (hs : ∀ p, up p ∈ s → down p ∉ s) : interaction ι (ket s) = 0 := by
  rw [interaction, _root_.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [doublon_ket, ite_eq_right (fun h => hs p h.1 h.2)]

@[simp] theorem interaction_vacuum : interaction ι (vacuum (Mode ι)) = 0 :=
  interaction_empty (by simp)

@[simp] theorem interaction_singleton (i : Mode ι) : interaction ι (ket {i}) = 0 := by
  apply interaction_empty
  intro p h₁ h₂
  exact up_ne_down p p ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)

end QM.Hubbard
end
