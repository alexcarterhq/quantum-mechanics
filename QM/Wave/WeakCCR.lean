module

public import QM.Wave.Kinetic
public import QM.Wave.WeylFourier
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Canonical uncertainty on the full intersection of domains

Translations act on the domain of position by a finite shift. Pairing this
identity with the initial state and moving one translation to the other side
of the inner product gives a scalar equation. Its derivative needs only the
momentum of the initial state. This proves the weak commutation relation
without assuming a domain for either operator product.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace ComplexConjugate Topology

namespace QM.Wave

/-- Finite translation covariance, including domain membership. -/
theorem position_translation_graph (a : ℝ) {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    (translation a ψ, translation a (position ⟨ψ, hx⟩) + (a : ℂ) • translation a ψ) ∈
      position.graph := by
  have h : ⇑(translation a (position ⟨ψ, hx⟩) + (a : ℂ) • translation a ψ) =ᵐ[volume]
      fun x : ℝ => (id x : ℂ) * translation a ψ x := by
    have he : position ⟨ψ, hx⟩ =ᵐ[volume] fun x => (x : ℂ) * ψ x :=
      diagonal_apply_ae (g := id) ψ hx
    filter_upwards [Lp.coeFn_add (translation a (position ⟨ψ, hx⟩)) ((a : ℂ) • translation a ψ),
      translation_ae_of_ae a he, Lp.coeFn_smul (a : ℂ) (translation a ψ), translation_ae a ψ]
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, h₄, id_eq, Complex.ofReal_sub]
    ring
  have hm : translation a ψ ∈ (diagonal id).domain :=
    mem_diagonal_iff.mpr ((Lp.memLp _).ae_eq h)
  exact (LinearPMap.image_iff hm).mp (Lp.ext (h.trans (diagonal_apply_ae _ hm).symm))

theorem position_translation_mem (a : ℝ) {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    translation a ψ ∈ position.domain :=
  LinearPMap.mem_domain_of_mem_graph (position_translation_graph a hx)

theorem position_translation (a : ℝ) {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    position ⟨translation a ψ, position_translation_mem a hx⟩ =
      translation a (position ⟨ψ, hx⟩) + (a : ℂ) • translation a ψ :=
  ((LinearPMap.image_iff (position_translation_mem a hx)).mpr
    (position_translation_graph a hx)).symm

theorem position_translation_pairing (a : ℝ) {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    ⟪position ⟨ψ, hx⟩, translation a ψ⟫ - ⟪translation (-a) ψ, position ⟨ψ, hx⟩⟫ =
      (a : ℂ) * ⟪ψ, translation a ψ⟫ := by
  have he : ⟪translation (-a) ψ, position ⟨ψ, hx⟩⟫ =
      ⟪ψ, translation a (position ⟨ψ, hx⟩)⟫ := by
    rw [← translation_symm, ← (translation a).inner_map_map ((translation a).symm ψ) _,
      (translation a).apply_symm_apply]
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint
    ⟨ψ, hx⟩ ⟨translation a ψ, position_translation_mem a hx⟩
  change ⟪position ⟨ψ, hx⟩, translation a ψ⟫ =
    ⟪ψ, position ⟨translation a ψ, position_translation_mem a hx⟩⟫ at hs
  rw [he, hs, position_translation a hx, inner_add_right, inner_smul_right, add_sub_cancel_left]

namespace FreeParticle

variable (P : FreeParticle)

/-- Differentiation of a real phase multiplier at parameter zero in L².
Only the weighted vector needs to be square integrable. -/
theorem phase_hasDerivAt_zero {ψ χ : Hilbert} {f : ℝ → ℝ} {F : ℝ → Hilbert}
    (hχ : χ =ᵐ[volume] fun x => (f x : ℂ) * ψ x)
    (hF : ∀ t, F t =ᵐ[volume] fun x => P.centralPhase (t * f x) * ψ x) :
    HasDerivAt F ((Complex.I / P.hbar) • χ) 0 := by
  let g := fun (t x : ℝ) => P.centralPhase (t * f x) * ψ x
  let v := fun x : ℝ => (Complex.I / P.hbar) * ((f x : ℂ) * ψ x)
  let w := fun (t x : ℝ) => P.centralPhase (t * f x) * v x
  have hd (t x : ℝ) : HasDerivAt (fun u => g u x) (w t x) t := by
    have hh := ((((hasDerivAt_id' t).mul_const (f x)).div_const P.hbar
      ).ofReal_comp.mul_const Complex.I).cexp.mul_const (ψ x)
    have he : w t x =
        P.centralPhase (t * f x) * (((1 * f x / P.hbar : ℝ) : ℂ) * Complex.I) * ψ x := by
      simp only [w, v, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one]
      ring
    rw [he]
    exact hh
  have hv : MemLp v 2 volume :=
    ((Lp.memLp χ).ae_eq hχ).const_mul (Complex.I / (P.hbar : ℂ))
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_dominated (fun u x => slope (fun t => g t x) 0 u) hv ?_ ?_ ?_
  · refine Eventually.of_forall fun u => ?_
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (u - 0)⁻¹ (F u - F 0), Lp.coeFn_sub (F u) (F 0),
      hF u, hF 0] with x h₁ h₂ h₃ h₄
    simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, slope_def_module, g]
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine Eventually.of_forall fun x => ?_
    have hb : ‖g u x - g 0 x‖ ≤ ‖v x‖ * ‖u - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => g t x) (f' := fun t => w t x)
        (fun t _ => (hd t x).hasDerivWithinAt)
        (fun t _ => by simp [w])
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ 0) (mem_univ u)
    rw [slope_def_module, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu))]
    exact hb.trans_eq (mul_comm _ _)
  · filter_upwards [Lp.coeFn_smul (Complex.I / (P.hbar : ℂ)) χ, hχ] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    simpa only [w, zero_mul, centralPhase_zero, one_mul, v] using (hd 0 x).tendsto_slope

/-- The momentum-boost parameter has generator iX/ℏ on the position domain. -/
theorem boost_derivative_zero {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    HasDerivAt (fun p => P.boost p ψ) ((Complex.I / P.hbar) • position ⟨ψ, hx⟩) 0 :=
  P.phase_hasDerivAt_zero (f := id) (diagonal_apply_ae ψ hx) (fun p => P.boost_ae p ψ)

/-- The generator of active translations on the momentum domain is −iP/ℏ. -/
theorem translation_derivative_zero {ψ : Hilbert} (hp : ψ ∈ P.momentumOperator.domain) :
    HasDerivAt (fun a => translation a ψ) ((-Complex.I / P.hbar) • P.momentumOperator ⟨ψ, hp⟩) 0 := by
  let χ := P.momentumOperator ⟨ψ, hp⟩
  have hχ : -fourier χ =ᵐ[volume] fun k => ((-P.momentum k : ℝ) : ℂ) * fourier ψ k := by
    filter_upwards [Lp.coeFn_neg (fourier χ), P.fourier_momentum_ae hp] with k h₁ h₂
    simp only [h₁, Pi.neg_apply, χ, h₂, Complex.ofReal_neg, neg_mul]
  have hf (a : ℝ) : fourier (translation a ψ) =ᵐ[volume]
      fun k => P.centralPhase (a * -P.momentum k) * fourier ψ k := by
    rw [P.fourier_translation]
    refine (P.boost_ae _ _).trans (Eventually.of_forall fun k => ?_)
    change P.centralPhase (P.momentum (-a) * k) * fourier ψ k =
      P.centralPhase (a * -P.momentum k) * fourier ψ k
    rw [show P.momentum (-a) * k = a * -P.momentum k by unfold momentum; ring]
  have hd := P.phase_hasDerivAt_zero (f := fun k => -P.momentum k)
    (F := fun a => fourier (translation a ψ)) hχ hf
  let L := fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun a => fourier.symm (fourier (translation a ψ)))
      (fourier.symm ((Complex.I / P.hbar) • -fourier χ)) 0 at h
  simpa only [map_smul, map_neg, fourier.symm_apply_apply, smul_neg, neg_div,
    neg_smul, χ] using h


/-- Weak canonical commutation holds without either second-order domain. -/
theorem weak_canonical_commutation {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) :
    ⟪position ⟨ψ, hx⟩, P.momentumOperator ⟨ψ, hp⟩⟫ -
        ⟪P.momentumOperator ⟨ψ, hp⟩, position ⟨ψ, hx⟩⟫ =
      (Complex.I * P.hbar) * (‖ψ‖ : ℂ) ^ 2 := by
  let X := position ⟨ψ, hx⟩
  let M := P.momentumOperator ⟨ψ, hp⟩
  have hd := P.translation_derivative_zero hp
  have hd' : HasDerivAt (fun t => translation (-t) ψ) ((Complex.I / P.hbar) • M) 0 := by
    have hn : HasDerivAt (fun t => translation t ψ) ((-Complex.I / P.hbar) • M) (-0 : ℝ) := by
      rw [neg_zero]
      exact hd
    simpa only [Function.comp_def, neg_div, neg_smul, one_smul, neg_neg] using
      hn.scomp 0 (hasDerivAt_id' (0 : ℝ)).neg
  have hL := (HasDerivAt.inner ℂ (hasDerivAt_const (0 : ℝ) X) hd).sub
    (HasDerivAt.inner ℂ hd' (hasDerivAt_const (0 : ℝ) X))
  have hR := (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul
    (HasDerivAt.inner ℂ (hasDerivAt_const (0 : ℝ) ψ) hd)
  have he : ((fun a => ⟪X, translation a ψ⟫) - fun a => ⟪translation (-a) ψ, X⟫) =
      ((fun a : ℝ => (a : ℂ)) * fun a => ⟪ψ, translation a ψ⟫) :=
    funext fun a => position_translation_pairing a hx
  rw [he] at hL
  have h := hL.unique hR
  simp only [X, M, inner_smul_right, inner_smul_left, inner_zero_right, inner_zero_left,
    add_zero, zero_add, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul,
    translation_zero, inner_self_eq_norm_sq_to_K, map_div₀, Complex.conj_I,
    Complex.conj_ofReal] at h
  rw [← mul_sub] at h
  change _ = (‖ψ‖ : ℂ) ^ 2 at h
  have hh := Complex.ofReal_ne_zero.mpr P.hbar_pos.ne'
  rw [← h, ← mul_assoc]
  have hc : (Complex.I * P.hbar) * (-Complex.I / P.hbar) = 1 := by
    rw [← mul_div_assoc]
    apply (div_eq_one_iff_eq hh).mpr
    calc
      _ = -(Complex.I ^ 2) * P.hbar := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]
  rw [hc, one_mul]

open LinearPMap (centeredCommutatorExpectation expectedValue_eq_inner
  sub_expectation_commutator_eq_raw variance covariance standardDeviation
  state_uncertainty_squared_with_covariance_of_centered_commutator
  state_uncertainty_of_centered_commutator)

theorem centered_commutation {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (hn : ‖ψ‖ = 1) :
    centeredCommutatorExpectation position P.momentumOperator ⟨ψ, hx⟩ hp =
      Complex.I * P.hbar := by
  have hX := LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint
  have hP := LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint
  have h₁ := expectedValue_eq_inner position hX ⟨ψ, hx⟩
  have h₂ := expectedValue_eq_inner P.momentumOperator hP ⟨ψ, hp⟩
  refine (sub_expectation_commutator_eq_raw ψ (position ⟨ψ, hx⟩)
    (P.momentumOperator ⟨ψ, hp⟩) _ _ h₁ ((hX ⟨ψ, hx⟩ ⟨ψ, hx⟩).trans h₁)
    h₂ ((hP ⟨ψ, hp⟩ ⟨ψ, hp⟩).trans h₂) hn).trans ?_
  rw [P.weak_canonical_commutation hx hp, hn, Complex.ofReal_one, one_pow, mul_one]

/-- The covariance-sensitive bound for any normalized vector in D(X) ∩ D(P). -/
theorem full_uncertainty {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (hn : ‖ψ‖ = 1) :
    (covariance position P.momentumOperator ⟨ψ, hx⟩ hp) ^ 2 + (P.hbar / 2) ^ 2 ≤
      variance position ⟨ψ, hx⟩ * variance P.momentumOperator ⟨ψ, hp⟩ :=
  state_uncertainty_squared_with_covariance_of_centered_commutator position
    P.momentumOperator ⟨ψ, hx⟩ hp (P.centered_commutation hx hp hn)

/-- The sharp uncertainty principle on the full intersection of domains. -/
theorem heisenberg_full {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (hn : ‖ψ‖ = 1) :
    P.hbar / 2 ≤ standardDeviation position ⟨ψ, hx⟩ *
      standardDeviation P.momentumOperator ⟨ψ, hp⟩ := by
  simpa only [abs_of_pos P.hbar_pos] using
    state_uncertainty_of_centered_commutator position P.momentumOperator ⟨ψ, hx⟩ hp
      (P.centered_commutation hx hp hn)

end FreeParticle
end QM.Wave
