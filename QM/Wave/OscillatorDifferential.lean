module

public import QM.Wave.OscillatorDomain
public import QM.Wave.WeakDerivative
import Physlib.Mathematics.InnerProductSpace.Gaussian

/-!
# The maximal distributional oscillator

The Hermite operator agrees with the oscillator differential expression
on every Schwartz function. Conversely, if that expression applied to
an L² state in the sense of distributions is represented by another L²
state, the pair belongs to the operator graph. In particular, both terms
in the Hamiltonian are then separately square-integrable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter SchwartzMap
open QuantumMechanics.OneDimension (positionOperatorSchwartz positionOperatorSchwartz_apply)
open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave

namespace Oscillator

variable (Q : Oscillator)

private theorem ground_schwartz : ∃ f : 𝓢(ℝ, ℂ), ⇑f = Q.mode 0 := by
  let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft
    (Units.mk0 Q.reference.ξ Q.reference.ξ_ne_zero)
  let c : ℂ := 1 / (Real.sqrt (Real.sqrt Real.pi * Q.reference.ξ) : ℂ)
  refine ⟨c • InnerProductSpace.gaussian ℂ B 0, ?_⟩
  funext x
  rw [smul_apply, smul_eq_mul, InnerProductSpace.gaussian_apply, sub_zero,
    Real.norm_eq_abs, sq_abs, mode, QuantumMechanics.OneDimension.HarmonicOscillator.eigenfunction_zero]
  change c * ((Real.exp (-2⁻¹ * (Q.reference.ξ⁻¹ * x) ^ 2) : ℝ) : ℂ) =
    c * Complex.exp (-(x : ℂ) ^ 2 / (2 * (Q.reference.ξ : ℂ) ^ 2))
  rw [Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- All normalized Hermite modes are Schwartz, by the three-term recurrence. -/
theorem mode_schwartz (n : ℕ) : ∃ f : 𝓢(ℝ, ℂ), ⇑f = Q.mode n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact Q.ground_schwartz
    | succ n =>
      obtain ⟨f, hf⟩ := ih n (by omega)
      obtain ⟨g, hg⟩ := ih (n - 1) (by omega)
      refine ⟨(Coherent.step n)⁻¹ • ((Q.positionWidth : ℂ)⁻¹ • positionOperatorSchwartz f -
        (Real.sqrt n : ℂ) • g), ?_⟩
      funext x
      simp only [smul_apply, sub_apply, smul_eq_mul,
        positionOperatorSchwartz_apply, hf, hg, Q.position_mode n x,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Q.positionWidth_pos.ne'),
        add_sub_cancel_left, inv_mul_cancel_left₀ (Coherent.step_ne_zero n)]

private theorem position_twice_mem (f : 𝓢(ℝ, ℂ)) :
    position ⟨f.toLp 2 volume, position_mem_schwartz f⟩ ∈ position.domain := by
  rw [position_schwartz]
  exact position_mem_schwartz _

theorem mem_domain_schwartz (f : 𝓢(ℝ, ℂ)) : f.toLp 2 volume ∈ Q.hamiltonian.op.domain :=
  (Q.domain_iff_squares _).mpr ⟨position_mem_schwartz f, Q.momentum_mem_schwartz f,
    position_twice_mem f, Q.momentum_twice_mem f⟩

/-- The operator has the classical differential expression on Schwartz input. -/
theorem differential_schwartz (f : 𝓢(ℝ, ℂ)) :
    ⇑(Q.hamiltonian.op ⟨f.toLp 2 volume, Q.mem_domain_schwartz f⟩) =ᵐ[volume]
      Q.differential f := by
  have hx := position_mem_schwartz f
  have hp := Q.momentum_mem_schwartz f
  have hxx := position_twice_mem f
  have hpp := Q.momentum_twice_mem f
  let V := ((Q.mass * Q.omega ^ 2 / 2 : ℝ) : ℂ)
  let X₂ := position ⟨_, hxx⟩
  let K := Q.toFreeParticle.hamiltonian.op ⟨_, Q.toFreeParticle.hamiltonian_mem_schwartz f⟩
  have hK : Q.hamiltonian.op ⟨_, Q.mem_domain_schwartz f⟩ = K + V • X₂ := by
    unfold K V X₂
    rw [Q.hamiltonian_eq_squares hx hp hxx hpp,
      Q.toFreeParticle.hamiltonian_eq_momentum_sq hp hpp, Complex.ofReal_div, Complex.ofReal_one,
      one_div]
  rw [hK]
  have hX₂ : ⇑X₂ =ᵐ[volume] fun x => (x : ℂ) ^ 2 * f x := by
    refine (diagonal_apply_ae (g := id) _ hxx).trans ?_
    filter_upwards [diagonal_apply_ae (g := id) _ hx, f.coeFn_toLp two_ne_zero volume] with x h₁ h₂
    change position ⟨_, hx⟩ x = _ at h₁
    rw [h₁, h₂, id_eq, sq, mul_assoc]
  filter_upwards [Lp.coeFn_add K (V • X₂), Lp.coeFn_smul V X₂,
    Q.toFreeParticle.kinetic_schwartz f, hX₂] with x h₁ h₂ h₃ h₄
  change K x = _ at h₃
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, differential]
  unfold V
  push_cast
  ring

theorem differential_test_integrable (f : 𝓢(ℝ, ℂ)) (ψ χ : Hilbert) :
    Integrable (fun x => conj (Q.differential f x) * ψ x) ∧
      Integrable (fun x => conj (f x) * χ x) :=
  ⟨(test_integral (Q.differential_schwartz f) ψ).1,
    (test_integral (f.coeFn_toLp two_ne_zero volume) χ).1⟩

/-- The distributional equation is sufficient even without assuming any
moments of the two input L² functions. All test integrals are absolutely
convergent by `differential_test_integrable`. -/
theorem graph_iff_distributional (ψ χ : Hilbert) :
    (ψ, χ) ∈ Q.hamiltonian.op.graph ↔
      ∀ f : 𝓢(ℝ, ℂ), (∫ x, conj (Q.differential f x) * ψ x) =
        ∫ x, conj (f x) * χ x := by
  constructor
  · intro hg f
    have hψ := LinearPMap.mem_domain_of_mem_graph hg
    rw [← (test_integral (Q.differential_schwartz f) ψ).2,
      ← (test_integral (f.coeFn_toLp two_ne_zero volume) χ).2,
      (LinearPMap.image_iff hψ).mpr hg]
    exact LinearPMap.IsSelfAdjoint.isSymmetric Q.hamiltonian.isSelfAdjoint_op
      ⟨_, Q.mem_domain_schwartz f⟩ ⟨ψ, hψ⟩
  · intro h
    have he (n : ℕ) : Q.system.modes.repr χ n =
        (Q.system.level n : ℂ) * Q.system.modes.repr ψ n := by
      obtain ⟨f, hf⟩ := Q.mode_schwartz n
      have hm : ⇑((Q.energy n : ℂ) • Q.system.modes n) =ᵐ[volume]
          Q.differential (Q.mode n) := by
        filter_upwards [Lp.coeFn_smul (Q.energy n : ℂ) (Q.system.modes n), Q.mode_ae n]
          with x h₁ h₂
        rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, Q.differential_mode]
      have hw := h f
      rw [hf, ← (test_integral hm ψ).2, ← (test_integral (Q.mode_ae n) χ).2,
        inner_smul_left, Complex.conj_ofReal] at hw
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, Q.system_level]
      exact hw.symm
    have hψ : ψ ∈ Q.hamiltonian.op.domain := by
      apply (Q.system.mem_domain_iff ψ).mpr
      simp_rw [← he]
      exact (Q.system.probability_hasSum χ).summable
    apply (LinearPMap.image_iff hψ).mp
    apply Q.system.modes.repr.injective
    apply lp.ext
    exact funext fun n => (he n).trans (Q.system.coefficient ⟨ψ, hψ⟩ n).symm

/-- An L² distributional Hamiltonian forces both pieces to be L². -/
theorem distributional_iff_squares (ψ : Hilbert) :
    (∃ χ : Hilbert, ∀ f : 𝓢(ℝ, ℂ), (∫ x, conj (Q.differential f x) * ψ x) =
      ∫ x, conj (f x) * χ x) ↔
      ∃ (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain),
        position ⟨ψ, hx⟩ ∈ position.domain ∧
        Q.momentumOperator ⟨ψ, hp⟩ ∈ Q.momentumOperator.domain := by
  rw [← Q.domain_iff_squares]
  simp_rw [← Q.graph_iff_distributional]
  exact ⟨fun ⟨_, hg⟩ => LinearPMap.mem_domain_of_mem_graph hg,
    fun h => ⟨_, (LinearPMap.image_iff h).mp rfl⟩⟩

end Oscillator

end QM.Wave
