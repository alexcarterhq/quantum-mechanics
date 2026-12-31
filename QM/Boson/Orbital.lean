module

public import QM.Boson.Action
import Mathlib.Tactic.Abel

/-!
# Orbitals and the one-particle sector

The creation operator for an orbital is linear in its one-particle
amplitudes. The corresponding annihilator is conjugate-linear. Creation
from the vacuum embeds the one-particle space isometrically, and the
second quantization acts there as exactly the original matrix.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def creator (u : ι → ℂ) : CoreOp ι := ∑ i, u i • cre i

def annihilator (u : ι → ℂ) : CoreOp ι := ∑ i, conj (u i) • ann i

theorem creator_apply (u : ι → ℂ) (x : core ι) :
    creator u x = ∑ i, u i • cre i x := by
  simp only [creator, LinearMap.sum_apply, LinearMap.smul_apply]

theorem annihilator_apply (u : ι → ℂ) (x : core ι) :
    annihilator u x = ∑ i, conj (u i) • ann i x := by
  simp only [annihilator, LinearMap.sum_apply, LinearMap.smul_apply]

theorem creator_single (j : ι) : creator (Pi.single j 1) = cre j := by
  simp [creator, Pi.single_apply, ite_smul]

theorem creator_sub (u v : ι → ℂ) (x : core ι) :
    creator (u - v) x = creator u x - creator v x := by
  simp only [creator_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem orbital_pair (u : ι → ℂ) : CorePair (creator u) (annihilator u) := by
  intro x y
  rw [creator_apply, annihilator_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (inner_smul_left (cre i x) y (u i)).trans
    ((congrArg (conj (u i) * ·) ((ladder_pair i).symm x y)).trans
      (inner_smul_right x (ann i y) (conj (u i))).symm)

theorem creator_grade (u : ι → ℂ) : Homogeneous (creator u) 0 1 := by
  intro n m h
  by_contra he
  have hz (i : ι) : (cre i (e n) : Space ι) m = 0 :=
    Classical.byContradiction fun hne => he (cre_grade i n m hne)
  apply h
  rw [creator_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, hz, smul_zero, Finset.sum_const_zero]

/-- The conjugate pairing for arbitrary orbitals holds for their closed extensions. -/
theorem orbital_adjoint (u : ι → ℂ) :
    (onCore (creator u)).closure.adjoint = (onCore (annihilator u)).closure := by
  rw [(orbital_pair u).closure_eq (creator_grade u)]
  exact maximal_adjoint_eq_closure (orbital_pair u).symm

theorem cre_creator (i : ι) (u : ι → ℂ) (x : core ι) :
    cre i (creator u x) = creator u (cre i x) := by
  rw [creator_apply, creator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg (u j • ·) (congrArg (fun A : CoreOp ι => A x) (cre_commute i j).eq)

theorem mode_creator (i : ι) (u : ι → ℂ) (x : core ι) :
    ann i (creator u x) = creator u (ann i x) + u i • x := by
  have h (j : ι) : ann i (cre j x) = cre j (ann i x) + if i = j then x else 0 := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact congrArg (fun A : CoreOp ι => A x) (ann_cre_same i)
    rw [ite_eq_right he, add_zero]
    exact congrArg (fun A : CoreOp ι => A x) (ann_cre_commute he).eq
  rw [creator_apply, creator_apply, map_sum]
  simp only [map_smul, h, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Orbital CCR with the one-particle inner product. -/
theorem orbital_ccr (u v : ι → ℂ) (x : core ι) :
    annihilator u (creator v x) - creator v (annihilator u x) =
      (∑ i, conj (u i) * v i) • x := by
  rw [annihilator_apply, annihilator_apply, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mode_creator, map_smul, smul_add, add_sub_cancel_left, smul_smul]

theorem transfer_creator (i j : ι) (u : ι → ℂ) (x : core ι) :
    transfer i j (creator u x) = creator u (transfer i j x) + u j • cre i x := by
  rw [transfer, mul_apply_eq_comp, mul_apply_eq_comp, mode_creator, map_add, cre_creator, map_smul]

/-- The commutator with a creation operator lifts the one-particle action. -/
theorem dGamma_creator (A : Matrix ι ι ℂ) (u : ι → ℂ) (x : core ι) :
    dGammaCore A (creator u x) = creator u (dGammaCore A x) + creator (A.mulVec u) x := by
  rw [dGammaCore_apply, dGammaCore_apply, map_sum, creator_apply (A.mulVec u),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [transfer_creator, smul_add, map_smul, smul_smul]

def oneParticle (u : ι → ℂ) : core ι := creator u (e 0)

theorem oneParticle_inner (u v : ι → ℂ) :
    ⟪(oneParticle u : Space ι), (oneParticle v : Space ι)⟫_ℂ = ∑ i, conj (u i) * v i := by
  change ⟪creator u (e 0), creator v (e 0)⟫_ℂ = _
  have hz : annihilator u (e 0) = 0 := by simp [annihilator_apply]
  have he := orbital_ccr u v (e 0)
  rw [hz, map_zero, sub_zero] at he
  rw [orbital_pair u, he]
  exact (inner_smul_right (e 0) (e 0) _).trans (by simp)

theorem oneParticle_apply (u : ι → ℂ) (i : ι) :
    (oneParticle u : Space ι) (up i 0) = u i := by
  have he : (oneParticle (Pi.single i 1) : Space ι) = ket (up i 0) := by
    rw [oneParticle, creator_single, cre_vacuum, coe_e]
  rw [← inner_ket_left, ← he, oneParticle_inner]
  simp [Pi.single_apply]

theorem dGamma_oneParticle (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    dGamma A ⟨(oneParticle u).val, core_le_dGamma A (oneParticle u).property⟩ =
      (oneParticle (A.mulVec u) : Space ι) := by
  rw [dGamma_on_core, oneParticle, dGamma_creator, dGammaCore_vacuum, map_zero, zero_add]
  rfl

theorem dGamma_entry (A : Matrix ι ι ℂ) (i j : ι) :
    (dGammaCore A (e (up j 0)) : Space ι) (up i 0) = A i j := by
  have h := congrArg (fun x : Space ι => x (up i 0)) (dGamma_oneParticle A (Pi.single j 1))
  rw [dGamma_on_core, Matrix.mulVec_single_one] at h
  change (dGammaCore A (oneParticle (Pi.single j 1)) : Space ι) (up i 0) =
    (oneParticle (fun k => A k j) : Space ι) (up i 0) at h
  rw [oneParticle_apply, oneParticle, creator_single, cre_vacuum] at h
  exact h

theorem dGammaCore_injective : Function.Injective (dGammaCore (ι := ι)) := by
  intro A B h
  ext i j
  rw [← dGamma_entry A i j, h, dGamma_entry]

end QM.Boson
end
