module

public import QM.Boson.Domain

/-!
# Bosonic canonical commutation relations

The algebraic relations hold in the endomorphism algebra of the invariant
core. Testing against its basis also proves the relations for the closed
operators on the intersection of the two natural product domains.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ann_cre_e (i : ι) (n : Occupation ι) :
    ann i (cre i (e n)) = ((n i : ℂ) + 1) • e n := by
  rw [cre_e, map_smul, ann_e, down_up, up_self, smul_smul, root_sq, Nat.cast_succ]

theorem cre_ann_e (i : ι) (n : Occupation ι) :
    cre i (ann i (e n)) = (n i : ℂ) • e n := by
  rw [ann_e, map_smul, cre_e, smul_smul]
  by_cases h : n i = 0
  · rw [h, root_zero, zero_mul, Nat.cast_zero, zero_smul, zero_smul]
  rw [up_down h, down_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h), root_sq]

theorem cre_commute (i j : ι) : Commute (cre i) (cre j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  apply coreOp_ext
  intro n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, cre_e, cre_e, map_smul, map_smul,
    cre_e, cre_e, up_other h, up_other (Ne.symm h), up_up i j, smul_comm]

theorem ann_commute (i j : ι) : Commute (ann i) (ann j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  apply coreOp_ext
  intro n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ann_e, ann_e, map_smul, map_smul,
    ann_e, ann_e, down_other h, down_other (Ne.symm h), down_down i j, smul_comm]

theorem ann_cre_commute {i j : ι} (h : i ≠ j) : Commute (ann i) (cre j) := by
  apply coreOp_ext
  intro n
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ann_e, cre_e, map_smul, map_smul,
    ann_e, cre_e, up_other (Ne.symm h), down_other h, down_up_other h, smul_comm]

theorem ann_cre_same (i : ι) : ann i * cre i = cre i * ann i + 1 := by
  apply coreOp_ext
  intro n
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
    ann_cre_e, cre_ann_e, add_smul, one_smul]

/-- [aᵢ,aⱼ†] = δᵢⱼ on the common invariant domain. -/
theorem ccr (i j : ι) :
    ann i * cre j - cre j * ann i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ann_cre_same, add_sub_cancel_left, ite_eq_left rfl]
  rw [(ann_cre_commute h).eq, sub_self, ite_eq_right h]

omit [DecidableEq ι] in
/-- A product acting on a vector in its actual domain can be tested by
the reverse product of core maps. -/
theorem product_apply (A B : CoreOp ι)
    (x : (maximalAdjoint A ∘ᵣ maximalAdjoint B).domain) (n : Occupation ι) :
    (maximalAdjoint A ∘ᵣ maximalAdjoint B) x n = row (B * A) x.val n := by
  rw [LinearPMap.compRestricted_apply, maximal_apply, row]
  exact maximal_pairing B _ (A (e n))

/-- Subtraction of partial maps takes the intersection of their domains. -/
def commutator (T S : Operator ι) : Operator ι := T ∘ᵣ S - S ∘ᵣ T

omit [DecidableEq ι] in
theorem commutator_apply (A B : CoreOp ι)
    (x : (commutator (maximalAdjoint A) (maximalAdjoint B)).domain) (n : Occupation ι) :
    commutator (maximalAdjoint A) (maximalAdjoint B) x n =
      row (B * A - A * B) x.val n := by
  change ((maximalAdjoint A ∘ᵣ maximalAdjoint B) ⟨x.val, x.property.1⟩ -
    (maximalAdjoint B ∘ᵣ maximalAdjoint A) ⟨x.val, x.property.2⟩) n = _
  rw [FunLike.coe_sub, Pi.sub_apply, product_apply, product_apply, row, row, row,
    LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left]

theorem ccr_closed (i j : ι) (x : (commutator (annihilation i) (creation j)).domain) :
    commutator (annihilation i) (creation j) x = if i = j then x.val else 0 := by
  apply lp.ext
  funext n
  have h := commutator_apply (cre i) (ann j) x n
  rw [ccr] at h
  by_cases he : i = j
  · subst j
    simpa [row, annihilation, creation] using h
  simpa [he, Ne.symm he, row, annihilation, creation] using h

theorem annihilation_commutator (i j : ι)
    (x : (commutator (annihilation i) (annihilation j)).domain) :
    commutator (annihilation i) (annihilation j) x = 0 := by
  apply lp.ext
  funext n
  have h := commutator_apply (cre i) (cre j) x n
  rw [(cre_commute i j).eq, sub_self] at h
  simpa [row, annihilation] using h

theorem creation_commutator (i j : ι)
    (x : (commutator (creation i) (creation j)).domain) :
    commutator (creation i) (creation j) x = 0 := by
  apply lp.ext
  funext n
  have h := commutator_apply (ann i) (ann j) x n
  rw [(ann_commute i j).eq, sub_self] at h
  simpa [row, creation] using h

end QM.Boson
end
