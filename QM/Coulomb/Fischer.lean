/-
The subspace argument is adapted from PhyslibAlpha's Hydrogen/Degeneracy.lean.
Copyright (c) 2026 Daniel Leonforte. Apache 2.0, see third_party/Physlib-LICENSE.
Here we use the dimension identity in the reverse direction and obtain a decomposition.
-/
module

public import PhyslibAlpha.QuantumMechanics.Hydrogen.Degeneracy

/-!
# Harmonic decomposition for the Coulomb problem

Every homogeneous polynomial is the sum of a harmonic polynomial of the same
degree and the squared radius times a homogeneous polynomial two degrees lower.
Evaluating at a point turns this identity into a radial recursion.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open MvPolynomial Space PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable {d : ℕ}

/-- The one-step Fischer decomposition, before evaluation. -/
theorem fischer (hd : 1 ≤ d) {n : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous (n + 2)) :
    ∃ A B : MvPolynomial (Fin d) ℝ, A ∈ harmonicSubmodule d (n + 2) ∧
      B.IsHomogeneous n ∧ P = A + rSq d * B := by
  let K := harmonicSubmodule d (n + 2)
  let L := homogeneousSubmodule (Fin d) ℝ n
  let V := homogeneousSubmodule (Fin d) ℝ (n + 2)
  let M := LinearMap.mulLeft ℝ (rSq d)
  let R := L.map M
  have : FiniteDimensional ℝ L := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin d) ℝ n)
  have : FiniteDimensional ℝ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin d) ℝ (n + 2))
  have : FiniteDimensional ℝ R := Module.Finite.map L M
  have hr : R ≤ V := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [mem_homogeneousSubmodule, add_comm n 2]
    exact (rSq_isHomogeneous d).mul ((mem_homogeneousSubmodule n Q).mp hQ)
  have hi : K ⊓ R = ⊥ := by
    rw [eq_bot_iff]
    rintro Q ⟨hQ, B, -, hB⟩
    exact (Submodule.mem_bot ℝ).mpr
      (eq_zero_of_polyLaplacian_eq_zero_of_eq_rSq_mul (LinearMap.mem_ker.mp hQ.2) hB.symm)
  have hinj : Function.Injective M := mul_right_injective₀ (rSq_ne_zero hd)
  have hR : Module.finrank ℝ R = Module.finrank ℝ L :=
    (Submodule.equivMapOfInjective M hinj L).finrank_eq.symm
  have hs : K ⊔ R = V := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left hr)
    have h := Submodule.finrank_sup_add_finrank_inf_eq K R
    rw [hi, finrank_bot, add_zero, hR] at h
    exact h.trans (finrank_harmonicSubmodule_add_finrank hd n)
  have h : P ∈ K ⊔ R := hs.symm ▸ (show P ∈ V from (mem_homogeneousSubmodule _ _).mpr hP)
  obtain ⟨A, hA, _, ⟨B, hB, rfl⟩, he⟩ := Submodule.mem_sup.mp h
  exact ⟨A, B, hA, (mem_homogeneousSubmodule n B).mp hB, he.symm⟩

theorem eval_rSq (x : Space d) : toFun (rSq d) x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Space.inner_eq_sum]
  simp [toFun, rSq]

/-- Powers of all linear functionals are available as homogeneous test polynomials. -/
theorem directional_power (p : Space d) (n : ℕ) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous n ∧
      ∀ x : Space d, toFun Q x = ⟪x,p⟫_ℝ ^ n := by
  let D : MvPolynomial (Fin d) ℝ := ∑ i, X i * C (p i)
  have hd : D.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_X ℝ i).mul (isHomogeneous_C (Fin d) (p i))
  refine ⟨D ^ n, by simpa using hd.pow n, fun x => ?_⟩
  simp [D, toFun, Space.inner_eq_sum]

end QM.Coulomb
