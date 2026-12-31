module

public import QM.Hubbard.Eta
import Mathlib.Tactic.Module

/-! # Pseudospin algebra and conservation of its quadratic Casimir -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

section Casimir
variable {M : Type*} [Fintype M]

/-- Dimensionless angular momentum convention. -/
def casimir (P M' Z : Op M) : Op M :=
  ((1 : ℂ) / 2) • (P * M' + M' * P) + Z * Z

theorem opposite_shifts {H P Q : Op M} {r : ℂ} (hp : bracket H P = r • P)
    (hq : bracket H Q = (-r) • Q) : Commute H (P*Q) := by
  rw [← bracket_eq_zero, bracket_mul_right, hp, hq, scale_mul, mul_scale]
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, smul_apply, neg_smul, add_neg_cancel]
  rfl

theorem casimir_conserved {H P Q Z : Op M} {r : ℂ} (hp : bracket H P = r • P)
    (hq : bracket H Q = (-r) • Q) (hz : Commute H Z) : Commute H (casimir P Q Z) := by
  have hqp := opposite_shifts hq (by rw [neg_neg, hp] : bracket H P = -(-r) • P)
  exact (commute_scale ((opposite_shifts hp hq).add_right hqp) _).add_right (hz.mul_right hz)

end Casimir

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {G : Bonds ι} {χ : ι → ℂ}

theorem charge_sum (ι : Type*) [LinearOrder ι] [Fintype ι] :
    ∑ p : ι, charge p = number (Mode ι) := by
  rw [number_eq_sum, ← Equiv.sum_comp (toLex : ι × Bool ≃ Mode ι) occupation,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  exact add_comm _ _

theorem etaMinus_sum (χ : ι → ℂ) :
    etaMinus χ = ∑ p, conj (χ p) • pairRemove p := by
  rw [etaMinus, etaPlus, adjoint_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_smul, Complex.star_def, pairRemove]

theorem remove_eta (χ : ι → ℂ) (p : ι) :
    bracket (pairRemove p) (etaPlus χ) = χ p • (1 - charge p) := by
  rw [etaPlus, bracket_sum_right, Finset.sum_eq_single p]
  · rw [bracket_scale_right, remove_create, ite_eq_left rfl]
  · intro q _ hq
    rw [bracket_scale_right, remove_create, ite_eq_right (Ne.symm hq), scale_zero]
  · simp

theorem eta_commutator (hu : UnitWeights χ) :
    bracket (etaMinus χ) (etaPlus χ) = (Fintype.card ι : ℂ) • (1 : Observable ι) -
      number (Mode ι) := by
  rw [etaMinus_sum, bracket_sum_left, ← charge_sum]
  have hs : ∑ _ : ι, (1 : Observable ι) = (Fintype.card ι : ℂ) • (1 : Observable ι) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply, Finset.sum_const, Finset.card_univ, smul_apply, Nat.cast_smul_eq_nsmul]
  rw [← hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bracket_scale_left, remove_eta]
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, smul_apply, smul_smul, Complex.conj_mul', hu p, Complex.ofReal_one,
    one_pow, one_smul]

def etaZ (ι : Type*) [LinearOrder ι] [Fintype ι] : Observable ι :=
  ((1 : ℂ) / 2) • (number (Mode ι) - (Fintype.card ι : ℂ) • (1 : Observable ι))

theorem etaZ_selfAdjoint (ι : Type*) [LinearOrder ι] [Fintype ι] :
    IsSelfAdjoint (etaZ ι) := by
  rw [isSelfAdjoint_iff, etaZ, star_smul, adjoint_sub, (number_selfAdjoint _).star_eq,
    star_smul]
  simp

theorem eta_ladder (hu : UnitWeights χ) :
    bracket (etaPlus χ) (etaMinus χ) = etaZ ι + etaZ ι := by
  rw [bracket_swap, eta_commutator hu, etaZ]
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply, neg_apply, smul_apply, sub_apply]
  module

theorem etaZ_plus (χ : ι → ℂ) : bracket (etaZ ι) (etaPlus χ) = etaPlus χ := by
  rw [etaZ, bracket_scale_left, bracket_sub_left, bracket_scale_left, number_eta,
    bracket_eq_zero.mpr (Commute.one_left _), scale_zero, sub_zero]
  apply ContinuousLinearMap.ext
  intro x
  simp only [smul_apply, add_apply]
  module

theorem etaZ_minus (χ : ι → ℂ) : bracket (etaZ ι) (etaMinus χ) = -etaMinus χ := by
  rw [etaMinus, bracket_swap, ← (etaZ_selfAdjoint ι).star_eq, ← bracket_star, etaZ_plus]

theorem etaZ_conserved (G : Bonds ι) (t : Couplings ι) (U μ : ℝ) :
    Commute (grand G t U μ) (etaZ ι) :=
  commute_scale ((number_grand G t U μ).symm.sub_right
    (commute_scale (Commute.one_right _) _)) _

def etaSq (χ : ι → ℂ) : Observable ι := casimir (etaPlus χ) (etaMinus χ) (etaZ ι)

theorem etaSq_conserved (hc : Staggered G χ) (t : Couplings ι) (U μ : ℝ) :
    Commute (grand G t U μ) (etaSq χ) := by
  apply casimir_conserved (grand_eta hc t U μ) _ (etaZ_conserved _ _ _ _)
  rw [grand_etaMinus hc, Complex.ofReal_neg]

end QM.Hubbard
end
