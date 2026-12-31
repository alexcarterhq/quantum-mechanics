module

public import QM.Wave.Operators
public import Physlib.QuantumMechanics.Operators.OneDimension.Position
public import Physlib.QuantumMechanics.Operators.Uncertainty

/-!
# Canonical commutation and uncertainty

The general inequality uses a pairing of vectors and only requires the state
to belong to each operator's domain. For the canonical pair we also justify
both operator products on Schwartz functions and obtain the sharp constant.
-/

@[expose] public section
noncomputable section

open LinearPMap MeasureTheory SchwartzMap FourierTransform
open QuantumMechanics.OneDimension (positionOperatorSchwartz
  positionOperatorSchwartz_apply positionOperatorSchwartz_apply_fun)
open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave

/-- The Robertson–Schrödinger bound for symmetric operators on the intersection
of their domains. No membership in either product domain is required. -/
theorem robertson_schrodinger {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →ₗ.[ℂ] H)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : A.domain) (hψ : (ψ : H) ∈ B.domain) (hn : ‖(ψ : H)‖ = 1) :
    (covariance A B ψ hψ) ^ 2 + (⟪A ψ, B ⟨ψ, hψ⟩⟫).im ^ 2 ≤
      variance A ψ * variance B ⟨ψ, hψ⟩ := by
  let φ : B.domain := ⟨ψ, hψ⟩
  let z := ⟪A ψ, B φ⟫
  have h₁ := expectedValue_eq_inner A hA ψ
  have h₂ := expectedValue_eq_inner B hB φ
  have hc : centeredCommutatorExpectation A B ψ hψ =
      Complex.I * ((2 * z.im : ℝ) : ℂ) := by
    calc
      _ = ⟪A ψ, B φ⟫ - ⟪B φ, A ψ⟫ :=
        sub_expectation_commutator_eq_raw (ψ : H) (A ψ) (B φ) _ _ h₁
          ((hA ψ ψ).trans h₁) h₂ ((hB φ φ).trans h₂) hn
      _ = z - conj z := by rw [show conj z = ⟪B φ, A ψ⟫ from inner_conj_symm _ _]
      _ = _ := by
        apply Complex.ext <;> simp
        ring
  have h := state_uncertainty_squared_with_covariance_of_centered_commutator A B ψ hψ hc
  rw [show 2 * z.im / 2 = z.im by ring] at h
  exact h

/-- Position is multiplication by the coordinate on Schwartz functions. -/
theorem position_schwartz_graph (f : 𝓢(ℝ, ℂ)) :
    (f.toLp 2 volume, (positionOperatorSchwartz f).toLp 2 volume) ∈ position.graph := by
  have h : ⇑((positionOperatorSchwartz f).toLp 2 volume) =ᵐ[volume]
      fun x : ℝ => (id x : ℂ) * f.toLp 2 volume x := by
    filter_upwards [(positionOperatorSchwartz f).coeFn_toLp two_ne_zero volume,
      f.coeFn_toLp two_ne_zero volume] with x h₁ h₂
    rw [h₁, positionOperatorSchwartz_apply, h₂, id_eq]
  have hm : f.toLp 2 volume ∈ (diagonal id).domain :=
    mem_diagonal_iff.mpr ((Lp.memLp _).ae_eq h)
  exact (LinearPMap.image_iff hm).mp (Lp.ext (h.trans (diagonal_apply_ae _ hm).symm))

theorem position_mem_schwartz (f : 𝓢(ℝ, ℂ)) : f.toLp 2 volume ∈ position.domain :=
  LinearPMap.mem_domain_of_mem_graph (position_schwartz_graph f)

theorem position_schwartz (f : 𝓢(ℝ, ℂ)) :
    position ⟨f.toLp 2 volume, position_mem_schwartz f⟩ = (positionOperatorSchwartz f).toLp 2 volume :=
  ((LinearPMap.image_iff (position_mem_schwartz f)).mpr (position_schwartz_graph f)).symm

namespace FreeParticle

variable (P : FreeParticle)

/-- Momentum acting on ordinary Schwartz functions with arbitrary positive ℏ. -/
def momentumSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (-Complex.I * P.hbar) • SchwartzMap.derivCLM ℂ ℂ f

theorem momentumSchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    P.momentumSchwartz f x = (-Complex.I * P.hbar) * deriv f x := rfl

theorem fourier_momentumSchwartz (f : 𝓢(ℝ, ℂ)) (k : ℝ) :
    𝓕 (P.momentumSchwartz f) k = (P.momentum k : ℂ) * 𝓕 f k := by
  have hd : Integrable (deriv f) := (SchwartzMap.derivCLM ℂ ℂ f).integrable
  rw [momentumSchwartz, fourier_smul]
  change (-Complex.I * P.hbar) * 𝓕 (deriv f) k = _
  rw [Real.fourier_deriv f.integrable f.differentiable hd]
  simp only [smul_eq_mul, momentum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    _ = -(Complex.I ^ 2) * (2 * Real.pi * P.hbar * k * 𝓕 f k) := by
      rw [SchwartzMap.fourier_coe]
      ring
    _ = _ := by rw [Complex.I_sq, neg_neg, one_mul]

theorem momentum_schwartz_graph (f : 𝓢(ℝ, ℂ)) :
    (f.toLp 2 volume, (P.momentumSchwartz f).toLp 2 volume) ∈ P.momentumOperator.graph := by
  have h : ⇑(fourier ((P.momentumSchwartz f).toLp 2 volume)) =ᵐ[volume]
      fun k => (P.momentum k : ℂ) * fourier (f.toLp 2 volume) k := by
    have hF (g : 𝓢(ℝ, ℂ)) : fourier (g.toLp 2 volume) = (𝓕 g).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq g
    rw [hF, hF]
    filter_upwards [(𝓕 (P.momentumSchwartz f)).coeFn_toLp two_ne_zero volume,
      (𝓕 f).coeFn_toLp two_ne_zero volume] with k h₁ h₂
    rw [h₁, h₂, P.fourier_momentumSchwartz]
  have hm : f.toLp 2 volume ∈ P.momentumOperator.domain :=
    P.mem_momentum_domain_iff.mpr ((Lp.memLp _).ae_eq h)
  apply (LinearPMap.image_iff hm).mp
  apply fourier.injective
  change _ = fourier (fourier.symm (diagonal P.momentum ⟨fourier (f.toLp 2 volume), hm⟩))
  rw [fourier.apply_symm_apply]
  exact Lp.ext (h.trans (diagonal_apply_ae _ _).symm)

theorem momentum_mem_schwartz (f : 𝓢(ℝ, ℂ)) : f.toLp 2 volume ∈ P.momentumOperator.domain :=
  LinearPMap.mem_domain_of_mem_graph (P.momentum_schwartz_graph f)

theorem momentum_schwartz (f : 𝓢(ℝ, ℂ)) :
    P.momentumOperator ⟨f.toLp 2 volume, P.momentum_mem_schwartz f⟩ = (P.momentumSchwartz f).toLp 2 volume :=
  ((LinearPMap.image_iff (P.momentum_mem_schwartz f)).mpr (P.momentum_schwartz_graph f)).symm

theorem position_mem_momentum (f : 𝓢(ℝ, ℂ)) :
    position ⟨f.toLp 2 volume, position_mem_schwartz f⟩ ∈ P.momentumOperator.domain := by
  rw [position_schwartz]
  exact P.momentum_mem_schwartz _

theorem momentum_mem_position (f : 𝓢(ℝ, ℂ)) :
    P.momentumOperator ⟨f.toLp 2 volume, P.momentum_mem_schwartz f⟩ ∈ position.domain := by
  rw [P.momentum_schwartz]
  exact position_mem_schwartz _

/-- The commutator is a vector equality in L² on the common invariant
Schwartz domain of the two self-adjoint operators. -/
theorem canonical_commutation (f : 𝓢(ℝ, ℂ)) :
    position ⟨_, P.momentum_mem_position f⟩ -
      P.momentumOperator ⟨_, P.position_mem_momentum f⟩ =
      (Complex.I * P.hbar) • f.toLp 2 volume := by
  have hxp : position ⟨_, P.momentum_mem_position f⟩ =
      (positionOperatorSchwartz (P.momentumSchwartz f)).toLp 2 volume := by
    symm
    apply (LinearPMap.image_iff (P.momentum_mem_position f)).mpr
    rw [P.momentum_schwartz]
    exact position_schwartz_graph _
  have hpx : P.momentumOperator ⟨_, P.position_mem_momentum f⟩ =
      (P.momentumSchwartz (positionOperatorSchwartz f)).toLp 2 volume := by
    symm
    apply (LinearPMap.image_iff (P.position_mem_momentum f)).mpr
    rw [position_schwartz]
    exact P.momentum_schwartz_graph _
  rw [hxp, hpx]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((positionOperatorSchwartz (P.momentumSchwartz f)).toLp 2 volume)
      ((P.momentumSchwartz (positionOperatorSchwartz f)).toLp 2 volume),
    (positionOperatorSchwartz (P.momentumSchwartz f)).coeFn_toLp two_ne_zero volume,
    (P.momentumSchwartz (positionOperatorSchwartz f)).coeFn_toLp two_ne_zero volume,
    Lp.coeFn_smul (Complex.I * P.hbar) (f.toLp 2 volume), f.coeFn_toLp two_ne_zero volume]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₄, Pi.sub_apply, Pi.smul_apply, h₂, h₃, h₅, smul_eq_mul,
    positionOperatorSchwartz_apply, momentumSchwartz_apply, positionOperatorSchwartz_apply_fun]
  have hd : deriv Complex.ofReal x = 1 := Complex.ofRealCLM.deriv.trans (by simp)
  rw [deriv_fun_mul, hd]
  · ring
  · exact Complex.ofRealCLM.differentiableAt
  · exact f.differentiableAt

theorem commutator_expectation (f : 𝓢(ℝ, ℂ)) (hn : ‖f.toLp 2 volume‖ = 1) :
    rawCommutatorExpectation position P.momentumOperator ⟨_, position_mem_schwartz f⟩
      (P.momentum_mem_schwartz f) (P.position_mem_momentum f) (P.momentum_mem_position f) =
      Complex.I * P.hbar := by
  rw [rawCommutatorExpectation, P.canonical_commutation, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp [hn]

/-- Covariance-sensitive uncertainty, with no domain witnesses left to supply. -/
theorem schwartz_uncertainty (f : 𝓢(ℝ, ℂ)) (hn : ‖f.toLp 2 volume‖ = 1) :
    (covariance position P.momentumOperator ⟨_, position_mem_schwartz f⟩
      (P.momentum_mem_schwartz f)) ^ 2 + (P.hbar / 2) ^ 2 ≤
      variance position ⟨_, position_mem_schwartz f⟩ *
        variance P.momentumOperator ⟨_, P.momentum_mem_schwartz f⟩ :=
  state_uncertainty_squared_with_covariance_of_raw_commutator position P.momentumOperator
    (LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint)
    (LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint)
    ⟨_, position_mem_schwartz f⟩ (P.momentum_mem_schwartz f) hn
    (P.position_mem_momentum f) (P.momentum_mem_position f) (P.commutator_expectation f hn)

/-- The Heisenberg position–momentum inequality for normalized Schwartz states. -/
theorem heisenberg (f : 𝓢(ℝ, ℂ)) (hn : ‖f.toLp 2 volume‖ = 1) :
    P.hbar / 2 ≤ standardDeviation position ⟨_, position_mem_schwartz f⟩ *
      standardDeviation P.momentumOperator ⟨_, P.momentum_mem_schwartz f⟩ := by
  simpa only [abs_of_pos P.hbar_pos] using
    state_uncertainty_of_raw_commutator position P.momentumOperator
      (LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint)
      (LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint)
      ⟨_, position_mem_schwartz f⟩ (P.momentum_mem_schwartz f) hn
      (P.position_mem_momentum f) (P.momentum_mem_position f) (P.commutator_expectation f hn)

end FreeParticle
end QM.Wave
