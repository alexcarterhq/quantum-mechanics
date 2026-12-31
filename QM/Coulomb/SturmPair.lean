module

public import QM.Coulomb.SturmAtom
import Mathlib.Tactic.Ring

/-!
# Coulomb orthogonality at fixed energy

At two distinct coupling constants, states at a common energy are orthogonal
with respect to the weight 1/r. We work directly with the L² potential term
on the shared operator domain, so all matrix elements converge.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable (H : HydrogenAtom 3) {E : ℝ}

theorem recouple_potential (k : ℝ) (x : SpaceDHilbertSpace 3)
    (hx : x ∈ H.potentialOperator.domain) (hy : x ∈ (recouple H k).potentialOperator.domain) :
    (H.k : ℂ) • (recouple H k).potentialOperator ⟨x,hy⟩ =
      (k : ℂ) • H.potentialOperator ⟨x,hx⟩ := by
  let v : H.potentialOperator.domain := ⟨x,hx⟩
  let w : (recouple H k).potentialOperator.domain := ⟨x,hy⟩
  rw [SpaceDHilbertSpace.ext_iff]
  filter_upwards [Lp.coeFn_smul (H.k : ℂ) ((recouple H k).potentialOperator w),
    Lp.coeFn_smul (k : ℂ) (H.potentialOperator v), potentialOperator_apply_ae H v,
    potentialOperator_apply_ae (recouple H k) w] with y h₁ h₂ h₃ h₄
  change H.potentialOperator v y = (H.potential y : ℂ) * x y at h₃
  change (recouple H k).potentialOperator w y = ((recouple H k).potential y : ℂ) * x y at h₄
  change ((H.k : ℂ) • (recouple H k).potentialOperator w) y =
    ((k : ℂ) • H.potentialOperator v) y
  rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h₃, h₄,
    HydrogenAtom.potential_eq, HydrogenAtom.potential_eq]
  change (H.k : ℂ) * (((-k * ‖y‖⁻¹ : ℝ) : ℂ) * x y) = _
  push_cast
  ring

/-- For distinct couplings the common-energy matrix element vanishes. -/
theorem recouple_orthogonal {k : ℝ} (hne : k ≠ H.k)
    (u : (hamiltonian H).domain)
    (hu : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3))
    (hv : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain)
    (v : (hamiltonian (recouple H k)).domain)
    (he : hamiltonian (recouple H k) v = (E : ℂ) • (v : SpaceDHilbertSpace 3)) :
    ⟪(v : SpaceDHilbertSpace 3), H.potentialOperator ⟨_,hv⟩⟫_ℂ = 0 := by
  let x := (u : SpaceDHilbertSpace 3)
  let A := recouple H k
  have hx : x ∈ (hamiltonian A).domain := (recouple_domain H k).symm ▸ u.property
  obtain ⟨hk,hv',hs⟩ := separate_terms H u
  obtain ⟨hk',hw,hs'⟩ := separate_terms A ⟨x,hx⟩
  have heq := LinearPMap.IsSelfAdjoint.isSymmetric (closure_self_adjoint A) v ⟨x,hx⟩
  change ⟪hamiltonian A v, x⟫_ℂ = ⟪(v : SpaceDHilbertSpace 3), hamiltonian A ⟨x,hx⟩⟫_ℂ at heq
  change hamiltonian A v = _ at he
  change hamiltonian H u = (E : ℂ) • x at hu
  rw [he, inner_smul_left, Complex.conj_ofReal, ← inner_smul_right, ← hu, hs, hs',
    inner_add_right, inner_add_right] at heq
  have hpair : ⟪(v : SpaceDHilbertSpace 3), H.potentialOperator ⟨_,hv⟩⟫_ℂ =
      ⟪(v : SpaceDHilbertSpace 3), A.potentialOperator ⟨x,hw⟩⟫_ℂ :=
    add_left_cancel (a := ⟪(v : SpaceDHilbertSpace 3), H.kineticOperator.closure ⟨_,hk⟩⟫_ℂ) heq
  have h := congrArg (fun y => ⟪(v : SpaceDHilbertSpace 3), y⟫_ℂ)
    (recouple_potential H k x hv hw)
  change ⟪(v : SpaceDHilbertSpace 3), (H.k : ℂ) • A.potentialOperator ⟨x,hw⟩⟫_ℂ =
    ⟪(v : SpaceDHilbertSpace 3), (k : ℂ) • H.potentialOperator ⟨_,hv⟩⟫_ℂ at h
  rw [inner_smul_right, inner_smul_right, ← hpair] at h
  exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self] :
    ((H.k : ℂ) - (k : ℂ)) *
      ⟪(v : SpaceDHilbertSpace 3), H.potentialOperator ⟨_,hv⟩⟫_ℂ = 0)).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast hne.symm))

/-- The usual Coulomb bound states are genuine eigenvectors of the closure. -/
theorem mode_eigen (hk : 0 < H.k) (n : ℕ)
    (P : (l : Fin (n + 1)) → harmonicSubmodule 3 l) :
    ∃ h : boundStateMapHS H (by decide) hk n P ∈ (hamiltonian H).domain,
      hamiltonian H ⟨_,h⟩ = (H.energyLevel n : ℂ) • boundStateMapHS H (by decide) hk n P := by
  unfold hamiltonian
  rw [← adjoint_eq_closure H]
  exact ⟨_, adjoint_boundStateMapHS H _ hk n P⟩

end QM.Coulomb
