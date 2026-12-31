module

public import QM.Wave.WeakCCR
import Mathlib.Tactic.Ring

/-!
# Weyl covariance of the position and momentum graphs

These identities take place on the maximal domains. They transport
expectations and standard deviations without assuming any second derivatives.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open Filter MeasureTheory QM.Wave
open scoped InnerProductSpace ComplexConjugate
open LinearPMap (expectedValue expectedValue_eq_re_inner standardDeviation
  standardDeviation_eq_sqrt_variance variance_eq_norm_sub_sq)

variable (P : FreeParticle)

theorem position_displacement_graph (a p : ℝ) {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    (P.displacement a p ψ, P.displacement a p (position ⟨ψ, hx⟩) +
      (a : ℂ) • P.displacement a p ψ) ∈ position.graph := by
  let D := P.displacement a p
  have he : ⇑(position ⟨ψ, hx⟩) =ᵐ[volume] fun x => (x : ℂ) * ψ x :=
    diagonal_apply_ae (g := id) ψ hx
  have h : ⇑(D (position ⟨ψ, hx⟩) + (a : ℂ) • D ψ) =ᵐ[volume]
      fun x => (id x : ℂ) * D ψ x := by
    filter_upwards [Lp.coeFn_add (D (position ⟨ψ, hx⟩)) ((a : ℂ) • D ψ),
      Lp.coeFn_smul (a : ℂ) (D ψ), P.displacement_ae a p (position ⟨ψ, hx⟩),
      P.displacement_ae a p ψ, shift_ae a he] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
    unfold D
    rw [h₃, h₄, h₅, id_eq, Complex.ofReal_sub]
    ring
  have hm : D ψ ∈ (diagonal id).domain := mem_diagonal_iff.mpr ((Lp.memLp _).ae_eq h)
  exact (LinearPMap.image_iff hm).mp (Lp.ext (h.trans (diagonal_apply_ae _ hm).symm))

theorem momentum_displacement_graph (a p : ℝ) {ψ : Hilbert} (hp : ψ ∈ P.momentumOperator.domain) :
    (P.displacement a p ψ, P.displacement a p (P.momentumOperator ⟨ψ, hp⟩) +
      (p : ℂ) • P.displacement a p ψ) ∈ P.momentumOperator.graph := by
  let M := P.momentumOperator ⟨ψ, hp⟩
  have h : ⇑(fourier (P.displacement a p M + (p : ℂ) • P.displacement a p ψ)) =ᵐ[volume]
      fun k => (P.momentum k : ℂ) * fourier (P.displacement a p ψ) k := by
    rw [map_add, map_smul, P.fourier_displacement, P.fourier_displacement]
    let D := P.dualDisplacement a p
    filter_upwards [Lp.coeFn_add (D (fourier M)) ((p : ℂ) • D (fourier ψ)),
      Lp.coeFn_smul (p : ℂ) (D (fourier ψ)), P.dualDisplacement_ae a p (fourier M),
      P.dualDisplacement_ae a p (fourier ψ),
      shift_ae (P.frequencyShift p) (P.fourier_momentum_ae hp)] with k h₁ h₂ h₃ h₄ h₅
    unfold D at h₁ h₂
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
    unfold M
    rw [h₅, P.momentum_sub, P.momentum_frequencyShift, Complex.ofReal_sub]
    ring
  have hm := P.mem_momentum_domain_iff.mpr ((Lp.memLp _).ae_eq h)
  apply (LinearPMap.image_iff hm).mp
  apply fourier.injective
  exact Lp.ext (h.trans (P.fourier_momentum_ae hm).symm)

theorem shifted_moments (T : Hilbert →ₗ.[ℂ] Hilbert) (U : Hilbert ≃ₗᵢ[ℂ] Hilbert)
    {ψ : Hilbert} (hm : ψ ∈ T.domain) (hn : ‖ψ‖ = 1)
    (hz : expectedValue T ⟨ψ, hm⟩ = 0) (x : ℝ)
    (hg : (U ψ, U (T ⟨ψ, hm⟩) + (x : ℂ) • U ψ) ∈ T.graph)
    {φ : ℂ} (hφ : ‖φ‖ = 1) {χ : Hilbert} (hχ : χ = φ • U ψ) (hd : χ ∈ T.domain) :
    expectedValue T ⟨χ, hd⟩ = x ∧
      standardDeviation T ⟨χ, hd⟩ = standardDeviation T ⟨ψ, hm⟩ := by
  subst χ
  have ht : T ⟨φ • U ψ, hd⟩ = φ • (U (T ⟨ψ, hm⟩) + (x : ℂ) • U ψ) :=
    ((LinearPMap.image_iff hd).mpr (T.graph.smul_mem φ hg)).symm
  have hμ : expectedValue T ⟨φ • U ψ, hd⟩ = x := by
    rw [expectedValue_eq_re_inner] at hz ⊢
    change (⟪φ • U ψ, T ⟨φ • U ψ, hd⟩⟫_ℂ).re = x
    rw [ht, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hφ,
      Complex.ofReal_one, one_pow, one_mul, inner_add_right, inner_smul_right,
      U.inner_map_map, U.inner_map_map, inner_self_eq_norm_sq_to_K, hn,
      RCLike.ofReal_one, one_pow, mul_one, Complex.add_re, Complex.ofReal_re]
    exact (congrArg (· + x) hz).trans (zero_add x)
  refine ⟨hμ, ?_⟩
  rw [standardDeviation_eq_sqrt_variance, variance_eq_norm_sub_sq, hμ, ht,
    standardDeviation_eq_sqrt_variance, variance_eq_norm_sub_sq, hz]
  change Real.sqrt (‖φ • (U (T ⟨ψ, hm⟩) + (x : ℂ) • U ψ) -
    (x : ℂ) • φ • U ψ‖ ^ 2) = _
  rw [smul_add, smul_comm (x : ℂ) φ, add_sub_cancel_right, norm_smul, hφ,
    one_mul, U.norm_map, Complex.ofReal_zero, zero_smul, sub_zero]

end QM.Coherent
end
