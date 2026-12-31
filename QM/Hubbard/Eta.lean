module

public import QM.Hubbard.LocalPair
import Mathlib.Tactic.Module

/-!
# Exact η pairing on a bipartite graph

The pair creator has a complex weight χ at each site. The
kinetic commutator vanishes as soon as adjacent weights sum to
zero. Unit modulus is needed later for the normalization, and is
not required for the commutator.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*}

def Staggered (G : Bonds ι) (χ : ι → ℂ) : Prop :=
  ∀ e ∈ G, χ e.1 + χ e.2 = 0

def UnitWeights (χ : ι → ℂ) : Prop := ∀ p, ‖χ p‖ = 1

def signs (color : ι → Bool) (p : ι) : ℂ := if color p then -1 else 1

theorem signs_unit (color : ι → Bool) : UnitWeights (signs color) := by
  intro p
  cases he : color p <;> simp [signs, he]

theorem signs_staggered {G : Bonds ι} {color : ι → Bool}
    (hc : ∀ e ∈ G, color e.1 ≠ color e.2) : Staggered G (signs color) := by
  intro e he
  have h := hc e he
  cases hl : color e.1 <;> cases hr : color e.2 <;> simp [signs, hl, hr] at h ⊢

variable [LinearOrder ι] [Fintype ι]

def splitPair (p q : ι) : Observable ι :=
  create (up p) * create (down q) + create (up q) * create (down p)

theorem splitPair_comm (p q : ι) : splitPair p q = splitPair q p := add_comm _ _

theorem line_pair (p q r : ι) :
    bracket (line p q) (pairCreate r) = if r = q then splitPair p q else 0 := by
  rw [pairCreate, line, Fintype.sum_bool, bracket_add_left, bracket_mul_right,
    bracket_mul_right, transfer_create, transfer_create, transfer_create, transfer_create]
  by_cases h : r = q
  · subst r
    simp only [up, down, label_eq, and_false, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, mul_zero, zero_mul, zero_add, add_zero]
    exact add_comm _ _
  simp [up, down, h, Ne.symm h]

def etaPlus (χ : ι → ℂ) : Observable ι := ∑ p, χ p • pairCreate p

def etaMinus (χ : ι → ℂ) : Observable ι := star (etaPlus χ)

theorem line_eta (χ : ι → ℂ) (p q : ι) :
    bracket (line p q) (etaPlus χ) = χ q • splitPair p q := by
  rw [etaPlus, bracket_sum_right, Finset.sum_eq_single q]
  · rw [bracket_scale_right, line_pair, ite_eq_left rfl]
  · intro r _ hr
    rw [bracket_scale_right, line_pair, ite_eq_right hr, scale_zero]
  · simp

theorem bond_eta (χ : ι → ℂ) (p q : ι) :
    bracket (bond p q) (etaPlus χ) = (χ p + χ q) • splitPair p q := by
  rw [bond_eq, bracket_add_left, line_eta, line_eta, splitPair_comm q p, add_comm]
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, smul_apply, add_smul]

variable {G : Bonds ι} {χ : ι → ℂ}

theorem kinetic_eta (hc : Staggered G χ) (t : Couplings ι) :
    bracket (kinetic G t) (etaPlus χ) = 0 := by
  rw [kinetic, bracket_sum_left]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [bracket_scale_left, bond_eta, hc e he, zero_scale, scale_zero]

theorem interaction_eta (χ : ι → ℂ) :
    bracket (interaction ι) (etaPlus χ) = etaPlus χ := by
  rw [etaPlus, bracket_sum_right]
  exact Finset.sum_congr rfl fun p _ => by rw [bracket_scale_right, interaction_pair]

theorem number_eta (χ : ι → ℂ) :
    bracket (number (Mode ι)) (etaPlus χ) = etaPlus χ + etaPlus χ := by
  rw [etaPlus, bracket_sum_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bracket_scale_right, number_pair, smul_add]

theorem hamiltonian_eta (hc : Staggered G χ) (t : Couplings ι) (U : ℝ) :
    bracket (hamiltonian G t U) (etaPlus χ) = (U : ℂ) • etaPlus χ := by
  rw [hamiltonian, bracket_add_left, kinetic_eta hc, bracket_scale_left, interaction_eta, zero_add]

/-- Spectrum-generating commutator. -/
theorem grand_eta (hc : Staggered G χ) (t : Couplings ι) (U μ : ℝ) :
    bracket (grand G t U μ) (etaPlus χ) = ((U - 2*μ : ℝ) : ℂ) • etaPlus χ := by
  rw [grand, bracket_sub_left, hamiltonian_eta hc, bracket_scale_left, number_eta]
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, add_apply, smul_apply, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  module

theorem grand_etaMinus (hc : Staggered G χ) (t : Couplings ι) (U μ : ℝ) :
    bracket (grand G t U μ) (etaMinus χ) = ((-(U - 2*μ) : ℝ) : ℂ) • etaMinus χ :=
  bracket_adjoint (grand_selfAdjoint G t U μ) (grand_eta hc t U μ)

theorem half_filling_symmetry (hc : Staggered G χ) (t : Couplings ι) (U : ℝ) :
    Commute (grand G t U (U / 2)) (etaPlus χ) := by
  rw [← bracket_eq_zero, grand_eta hc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    sub_self, Complex.ofReal_zero, zero_scale]

end QM.Hubbard
end
