module

public import QM.Coulomb.FreeBridge
public import QM.Coulomb.SpectralType

/-!
# Absence of eigenvalues in the repulsive and free Coulomb models
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open Set
open Compact

variable (H : HydrogenAtom 3)

/-- For a repulsive or zero potential, the potential form is nonnegative,
and equality forces the potential operator to annihilate the input. -/
theorem repulsive_potential (hk : H.k ≤ 0) (u : H.potentialOperator.domain) :
    0 ≤ (⟪u.val,H.potentialOperator u⟫_ℂ).re ∧
      ((⟪u.val,H.potentialOperator u⟫_ℂ).re = 0 → H.potentialOperator u = 0) := by
  let F := fun x : Space 3 => ⟪u.val x, H.potentialOperator u x⟫_ℂ
  have hi : Integrable F volume := L2.integrable_inner u.val (H.potentialOperator u)
  have he : (fun x => (F x).re) =ᵐ[volume] fun x => H.potential x * ‖u.val x‖ ^ 2 := by
    filter_upwards [PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H u] with x hx
    change H.potentialOperator u x = (H.potential x : ℂ) * u.val x at hx
    unfold F
    rw [hx, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hn : 0 ≤ᵐ[volume] (fun x => (F x).re) := by
    filter_upwards [he] with x hx
    rw [hx, HydrogenAtom.potential_eq]
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hk)
      (inv_nonneg.mpr (norm_nonneg _))) (sq_nonneg _)
  have hi' : (⟪u.val,H.potentialOperator u⟫_ℂ).re = ∫ x, (F x).re :=
    (integral_re hi).symm
  rw [hi']
  refine ⟨integral_nonneg_of_ae hn,fun hz => ?_⟩
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn hi.re).mp hz
  apply Lp.ext
  filter_upwards [heq, he, PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H u,
    Lp.coeFn_zero ℂ 2 (volume (α := Space 3))] with x h₁ h₂ hx h₃
  change H.potentialOperator u x = (H.potential x : ℂ) * u.val x at hx
  rw [hx,h₃]
  rcases mul_eq_zero.mp (show H.potential x * ‖u.val x‖ ^ 2 = 0 from h₂.symm.trans h₁)
    with h | h
  · simp [h]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h),mul_zero]
    rfl

/-- For either sign of the potential, a stationary state has kinetic
expectation −E times its squared norm, with no normalization assumption. -/
theorem virial_kinetic {E : ℝ} (u : (hamiltonian H).domain)
    (he : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3)) :
    ⟪u.val,kineticPart H u⟫_ℂ = -(E : ℂ) * (‖u.val‖ : ℂ) ^ 2 := by
  have hp : ⟪u.val,potentialPart H u⟫_ℂ = 2 * (E:ℂ) * (‖u.val‖ : ℂ) ^ 2 :=
    virial_potential H u he (potential_inclusion H u.property)
  have h := congrArg (inner ℂ u.val) ((decompose H u).symm.trans he)
  rw [inner_add_right, hp, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal] at h
  rw [eq_sub_iff_add_eq.mpr h]
  ring

theorem repulsive_no_eigenvalues (hk : H.k ≤ 0) :
    (hamiltonian H).pointSpectrum = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨E,rfl⟩ := (LinearPMap.IsSelfAdjoint.isSymmetric
    (closure_self_adjoint H)).pointSpectrum_real hz
  obtain ⟨u,hu,he⟩ := (Wave.mem_pointSpectrum_iff _ _).mp hz
  have hK : 0 ≤ (⟪u.val,kineticPart H u⟫_ℂ).re :=
    kinetic_nonnegative H.toSpaceDQuantumSystem
      (Submodule.inclusion (domain_eq_kinetic H).le u)
  rw [virial_kinetic H u he, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hK
  have hV := repulsive_potential H hk ⟨_, potential_inclusion H u.property⟩
  have hpair : (⟪u.val,potentialPart H u⟫_ℂ).re = 2 * E * ‖u.val‖ ^ 2 := by
    change (⟪u.val,H.potentialOperator ⟨_,potential_inclusion H u.property⟩⟫_ℂ).re = _
    rw [virial_potential H u he, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hzero : potentialPart H u = 0 := by
    apply hV.2
    apply le_antisymm _ hV.1
    change (⟪u.val,potentialPart H u⟫_ℂ).re ≤ 0
    linarith
  have hfree : (E:ℂ) ∈ H.kineticOperator.closure.pointSpectrum := by
    rw [decompose, hzero, add_zero] at he
    exact (Wave.mem_pointSpectrum_iff _ _).mpr
      ⟨Submodule.inclusion (domain_eq_kinetic H).le u, hu, he⟩
  rw [kinetic_no_eigenvalues] at hfree
  exact hfree

end QM.Coulomb
