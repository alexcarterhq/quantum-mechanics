module

public import QM.Wave.FourierRevival
public import QM.Wave.WeylDerivative

/-!
# Heisenberg evolution of the oscillator quadratures

The position and momentum operators rotate under the unitary dynamics.
The argument differentiates the bounded Weyl operators in Hilbert norm,
so neither a second derivative of the state nor a product of two
unbounded observables is required. Both laws hold throughout D(X) ∩ D(P).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ComplexInnerProductSpace Topology

namespace QM.Wave

namespace Oscillator

variable (Q : Oscillator)

private theorem rotateX_scale (t a p r : ℝ) :
    Q.rotateX t (a * r) (p * r) = Q.rotateX t a p * r := by
  unfold rotateX
  ring

private theorem rotateP_scale (t a p r : ℝ) :
    Q.rotateP t (a * r) (p * r) = Q.rotateP t a p * r := by
  unfold rotateP
  ring

/-- Differentiate the rotated displacement after oscillator evolution. -/
theorem displacement_evolution_derivative {ψ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ Q.momentumOperator.domain) (t a p : ℝ) :
    HasDerivAt (fun r => Q.displacement (a * r) (p * r) (Q.evolution t ψ))
      ((Complex.I / Q.hbar) • Q.evolution t
        ((Q.rotateP (-t) a p : ℂ) • position ⟨ψ, hx⟩ -
        (Q.rotateX (-t) a p : ℂ) • Q.momentumOperator ⟨ψ, hp⟩)) 0 := by
  have hd := Q.displacement_derivative_zero hx hp (Q.rotateX (-t) a p) (Q.rotateP (-t) a p)
  have h := ((Q.evolution t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  simp_rw [Q.displacement_evolve, Q.rotateX_scale, Q.rotateP_scale]
  rw [← _root_.map_smul]
  exact h

/-- Position rotates into the initial linear combination X cos(ωt)
+ P sin(ωt)/(mω), with domain membership included in the graph statement. -/
theorem position_evolution_graph {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) (t : ℝ) :
    (Q.evolution t ψ, Q.evolution t
      ((Real.cos (Q.omega * t) : ℂ) • position ⟨ψ, hx⟩ +
        ((Real.sin (Q.omega * t) / (Q.mass * Q.omega) : ℝ) : ℂ) •
          Q.momentumOperator ⟨ψ, hp⟩)) ∈ position.graph := by
  have hd := Q.displacement_evolution_derivative hx hp t 0 1
  have hx' : Q.rotateX (-t) 0 1 = -(Real.sin (Q.omega * t) / (Q.mass * Q.omega)) := by
    rw [rotateX, mul_neg, Real.sin_neg]
    ring
  have hp' : Q.rotateP (-t) 0 1 = Real.cos (Q.omega * t) := by
    simp [rotateP]
  simp only [zero_mul, one_mul, FreeParticle.displacement_zero_position, hx', hp',
    Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at hd
  have hm := (Q.position_domain_iff_boost (Q.evolution t ψ) 0).mpr hd.differentiableAt
  apply (LinearPMap.image_iff hm).mp
  exact smul_right_injective Hilbert (div_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne')) (hd.unique (Q.boost_derivative_zero hm))

/-- Momentum rotates into P cos(ωt) − mω X sin(ωt). -/
theorem momentum_evolution_graph {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) (t : ℝ) :
    (Q.evolution t ψ, Q.evolution t
      ((Real.cos (Q.omega * t) : ℂ) • Q.momentumOperator ⟨ψ, hp⟩ -
        ((Q.mass * Q.omega * Real.sin (Q.omega * t) : ℝ) : ℂ) • position ⟨ψ, hx⟩)) ∈
      Q.momentumOperator.graph := by
  have hd := Q.displacement_evolution_derivative hx hp t 1 0
  have hx' : Q.rotateX (-t) 1 0 = Real.cos (Q.omega * t) := by
    simp [rotateX]
  have hp' : Q.rotateP (-t) 1 0 = Q.mass * Q.omega * Real.sin (Q.omega * t) := by
    simp [rotateP]
  simp only [zero_mul, one_mul, FreeParticle.displacement_zero_momentum, hx', hp'] at hd
  have hm := (Q.momentum_domain_iff_translation (Q.evolution t ψ) 0).mpr hd.differentiableAt
  apply (LinearPMap.image_iff hm).mp
  have he := hd.unique (Q.translation_derivative_zero hm)
  rw [← neg_sub, _root_.map_neg, smul_neg, ← neg_smul, ← neg_div] at he
  exact smul_right_injective Hilbert (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne')) he

/-- Invariance of the full common domain, in both time directions. -/
theorem common_domain_iff (ψ : Hilbert) (t : ℝ) :
    Q.evolution t ψ ∈ position.domain ∧ Q.evolution t ψ ∈ Q.momentumOperator.domain ↔
      ψ ∈ position.domain ∧ ψ ∈ Q.momentumOperator.domain := by
  have h {φ : Hilbert} (hφ : φ ∈ position.domain ∧ φ ∈ Q.momentumOperator.domain) (s : ℝ) :
      Q.evolution s φ ∈ position.domain ∧ Q.evolution s φ ∈ Q.momentumOperator.domain :=
    ⟨LinearPMap.mem_domain_of_mem_graph (Q.position_evolution_graph hφ.1 hφ.2 s),
      LinearPMap.mem_domain_of_mem_graph (Q.momentum_evolution_graph hφ.1 hφ.2 s)⟩
  exact ⟨fun hw => by simpa only [Q.undo_evolution] using h hw (-t), fun hw => h hw t⟩

/-- For states with finite second moments both measured means follow the
classical phase-space rotation. Normalization is unnecessary. -/
theorem mean_position_evolution {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) (t : ℝ) :
    Integrable id (born (Q.evolution t ψ)) ∧
      (∫ x, x ∂born (Q.evolution t ψ)) =
        Q.rotateX t (∫ x, x ∂born ψ) (∫ p, p ∂Q.measureMomentum ψ) := by
  have hg := Q.position_evolution_graph hx hp t
  have hm := LinearPMap.mem_domain_of_mem_graph hg
  refine ⟨(position_mean hm).1, ?_⟩
  rw [(position_mean hm).2, (position_mean hx).2, (Q.momentum_mean hp).2]
  simp only [LinearPMap.expectedValue_eq_re_inner]
  rw [← (LinearPMap.image_iff hm).mpr hg, Q.evolution_inner, inner_add_right,
    inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, rotateX]
  ring

theorem mean_momentum_evolution {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) (t : ℝ) :
    Integrable id (Q.measureMomentum (Q.evolution t ψ)) ∧
      (∫ p, p ∂Q.measureMomentum (Q.evolution t ψ)) =
        Q.rotateP t (∫ x, x ∂born ψ) (∫ p, p ∂Q.measureMomentum ψ) := by
  have hg := Q.momentum_evolution_graph hx hp t
  have hm := LinearPMap.mem_domain_of_mem_graph hg
  refine ⟨(Q.momentum_mean hm).1, ?_⟩
  rw [(Q.momentum_mean hm).2, (position_mean hx).2, (Q.momentum_mean hp).2]
  simp only [LinearPMap.expectedValue_eq_re_inner]
  rw [← (LinearPMap.image_iff hm).mpr hg, Q.evolution_inner, inner_sub_right,
    inner_smul_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, rotateP]
  ring

theorem phase_space_equation (a p t : ℝ) :
    HasDerivAt (fun s => Q.rotateX s a p) (Q.rotateP t a p / Q.mass) t ∧
    HasDerivAt (fun s => Q.rotateP s a p) (-(Q.mass * Q.omega ^ 2) * Q.rotateX t a p) t := by
  have hd : HasDerivAt (fun s : ℝ => Q.omega * s) Q.omega t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul Q.omega
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  unfold rotateX rotateP
  constructor
  · refine ((hd.cos.const_mul a).add
      (hd.sin.const_mul (p / (Q.mass * Q.omega)))).congr_deriv ?_
    field_simp
    ring
  · refine ((hd.cos.const_mul p).sub
      (hd.sin.const_mul (Q.mass * Q.omega * a))).congr_deriv ?_
    field_simp
    ring

/-- Ehrenfest equations for the actual position and momentum distributions.
No assumption that the wavefunction is strongly differentiable is used. -/
theorem ehrenfest {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ Q.momentumOperator.domain) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, x ∂born (Q.evolution s ψ))
      ((∫ p, p ∂Q.measureMomentum (Q.evolution t ψ)) / Q.mass) t ∧
    HasDerivAt (fun s => ∫ p, p ∂Q.measureMomentum (Q.evolution s ψ))
      (-(Q.mass * Q.omega ^ 2) * (∫ x, x ∂born (Q.evolution t ψ))) t := by
  simp_rw [fun s => (Q.mean_position_evolution hx hp s).2,
    fun s => (Q.mean_momentum_evolution hx hp s).2]
  exact Q.phase_space_equation _ _ t

end Oscillator

end QM.Wave
