module

public import QM.Coulomb.Continuum
public import QM.Coulomb.Virial
public import QM.Coulomb.Ground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scattering energies and the absence of embedded eigenvalues

For an attractive Coulomb field all eigenvalues are strictly negative.
All nonnegative energies, including zero, belong to the continuous spectrum.
These results concern the spectrum on the physical Hilbert space. They do
not assert absolute continuity of a scalar spectral measure.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

/-- The Coulomb quadratic form is strictly negative on nonzero vectors of
the operator domain. The single point r = 0 has zero volume. -/
theorem potential_negative (hk : 0 < H.k) (u : H.potentialOperator.domain)
    (hne : (u : SpaceDHilbertSpace 3) ≠ 0) :
    (⟪(u : SpaceDHilbertSpace 3), H.potentialOperator u⟫_ℂ).re < 0 := by
  let ψ := (u : SpaceDHilbertSpace 3)
  let F := fun x : Space 3 => ⟪ψ x, H.potentialOperator u x⟫_ℂ
  have hi : Integrable F volume := L2.integrable_inner ψ (H.potentialOperator u)
  have he : (fun x => -(F x).re) =ᵐ[volume] fun x => H.k * ‖x‖⁻¹ * ‖ψ x‖ ^ 2 := by
    filter_upwards [PhyslibAlpha.Hydrogen.potentialOperator_apply_ae H u] with x hx
    change H.potentialOperator u x = (H.potential x : ℂ) * ψ x at hx
    unfold F
    rw [hx, RCLike.inner_apply, mul_assoc, Complex.mul_conj', HydrogenAtom.potential_eq]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hn : 0 ≤ᵐ[volume] (fun x => -(F x).re) := by
    filter_upwards [he] with x hx
    rw [hx]
    exact mul_nonneg (mul_nonneg hk.le (inv_nonneg.mpr (norm_nonneg _))) (sq_nonneg _)
  have hp : 0 < ∫ x, -(F x).re := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
    intro hz
    have heq := (integral_eq_zero_iff_of_nonneg_ae hn hi.re.neg).mp hz.symm
    apply hne
    apply Lp.ext
    filter_upwards [heq, he, show ∀ᵐ x : Space 3 ∂volume, x ≠ 0 by simp [ae_iff],
      Lp.coeFn_zero ℂ 2 (volume (α := Space 3))] with x h₁ h₂ hx h₃
    have hu : H.k * ‖x‖⁻¹ * ‖ψ x‖ ^ 2 = 0 := h₂.symm.trans h₁
    have hx' := mul_ne_zero hk.ne' (inv_ne_zero (norm_ne_zero_iff.mpr hx))
    exact (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hu).resolve_left hx'))).trans h₃.symm
  rw [integral_neg] at hp
  rw [L2.inner_def]
  change (∫ x, F x).re < 0
  have hr : (∫ x, (F x).re) = (∫ x, F x).re := integral_re hi
  rw [← hr]
  exact neg_pos.mp hp

variable {E : ℝ}

/-- Both terms of the energy of a stationary state. -/
theorem virial (u : (hamiltonian H).domain)
    (he : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3))
    (hn : ‖(u : SpaceDHilbertSpace 3)‖ = 1) :
    ∃ (ht : (u : SpaceDHilbertSpace 3) ∈ H.kineticOperator.closure.domain)
      (hv : (u : SpaceDHilbertSpace 3) ∈ H.potentialOperator.domain),
      ⟪(u : SpaceDHilbertSpace 3), H.kineticOperator.closure ⟨_,ht⟩⟫_ℂ = -(E:ℂ) ∧
      ⟪(u : SpaceDHilbertSpace 3), H.potentialOperator ⟨_,hv⟩⟫_ℂ = 2 * (E:ℂ) := by
  obtain ⟨ht,hv,hs⟩ := separate_terms H u
  have hp := virial_potential H u he hv
  rw [hn, Complex.ofReal_one, one_pow, mul_one] at hp
  refine ⟨ht,hv,?_,hp⟩
  have ha := congrArg (inner ℂ (u : SpaceDHilbertSpace 3)) (hs.symm.trans he)
  rw [inner_add_right, hp, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at ha
  simp only [RCLike.ofReal_one, one_pow, mul_one] at ha
  rw [eq_sub_iff_add_eq.mpr ha]
  ring

theorem eigenvalue_negative (hk : 0 < H.k) (u : (hamiltonian H).domain)
    (hne : (u : SpaceDHilbertSpace 3) ≠ 0)
    (he : hamiltonian H u = (E : ℂ) • (u : SpaceDHilbertSpace 3)) : E < 0 := by
  obtain ⟨_,hv,_⟩ := separate_terms H u
  have hneg := potential_negative H hk ⟨_,hv⟩ hne
  have heq := virial_potential H u he hv
  rw [heq, show 2 * (E:ℂ) * (‖(u : SpaceDHilbertSpace 3)‖ : ℂ) ^ 2 =
    ((2 * E * ‖(u : SpaceDHilbertSpace 3)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at hneg
  by_contra! hE
  exact hneg.not_ge (by positivity)

theorem not_eigenvalue (hk : 0 < H.k) (hE : 0 ≤ E) :
    (E:ℂ) ∉ (hamiltonian H).pointSpectrum := by
  intro h
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp (LinearPMap.mem_pointSpectrum_iff.mp h)
  let u : (hamiltonian H).domain := ⟨x.val,x.property.1⟩
  have he := LinearMap.mem_ker.mp hx
  change hamiltonian H u - (E:ℂ) • (u : SpaceDHilbertSpace 3) = 0 at he
  exact hE.not_gt (eigenvalue_negative H hk u (fun hz => hne (Subtype.ext hz)) (sub_eq_zero.mp he))

/-- The entire nonnegative half-line lies in the continuous spectrum. -/
theorem nonnegative_continuous (hk : 0 < H.k) (hE : 0 ≤ E) :
    (E:ℂ) ∈ (hamiltonian H).continuousSpectrum := by
  have hs := nonnegative_spectrum H hE
  rw [LinearPMap.IsClosed.spectrum_eq (closure_self_adjoint H).isClosed,
    LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty (closure_self_adjoint H),
    Set.union_empty] at hs
  exact hs.resolve_left (not_eigenvalue H hk hE)

/-- A normalized input cannot have a deterministic nonnegative energy. -/
theorem no_sharp_scattering_state (hk : 0 < H.k) (hE : 0 ≤ E)
    (u : SpaceDHilbertSpace 3) (hu : ‖u‖ = 1) :
    (Spectral.energyLaw (hamiltonian H) (closure_self_adjoint H) u hu : Measure ℝ) ≠
      Measure.dirac E := by
  intro he
  obtain ⟨hx,heq⟩ := (Spectral.law_dirac_iff _ (closure_self_adjoint H) u hu E).mp he
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  exact hE.not_gt (eigenvalue_negative H hk ⟨u,hx⟩ hn heq)

end QM.Coulomb
