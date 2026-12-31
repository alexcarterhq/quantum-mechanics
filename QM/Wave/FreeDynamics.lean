module

public import QM.Wave.SpectralBridge
public import QM.Wave.SpectralVariance
public import QM.Wave.WeylDerivative

/-!
# Free Heisenberg evolution on the common domain

The Weyl law for free motion can be differentiated at the identity on
D(X) ∩ D(P). This gives the unbounded operator identities including their
domain hypotheses, and the Ehrenfest equations for the measured means.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexInnerProductSpace

namespace QM.Wave.FreeParticle

variable (P : FreeParticle)

/-- The position graph relation on D(X) ∩ D(P). -/
theorem position_propagator_graph {ψ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ) :
    (P.propagator t ψ, P.propagator t (position ⟨ψ, hx⟩ +
      ((t / P.mass : ℝ) : ℂ) • P.momentumOperator ⟨ψ, hp⟩)) ∈ position.graph := by
  have hd := P.displacement_derivative_zero hx hp (-(t / P.mass)) 1
  simp only [one_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul,
    sub_neg_eq_add] at hd
  let U := (P.propagator t).toContinuousLinearEquiv.toContinuousLinearMap
  have h := (U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have he (r : ℝ) : U (P.displacement (-(t / P.mass) * r) r ψ) =
      P.boost r (P.propagator t ψ) := by
    change P.propagator t _ = _
    rw [P.propagator_displacement, show -(t / P.mass) * r + t * r / P.mass = 0 by ring,
      P.displacement_zero_position]
  have hd' : HasDerivAt (fun r => P.boost r (P.propagator t ψ))
      ((Complex.I / P.hbar) • P.propagator t (position ⟨ψ, hx⟩ +
        ((t / P.mass : ℝ) : ℂ) • P.momentumOperator ⟨ψ, hp⟩)) 0 := by
    simp_rw [← he]
    rw [← _root_.map_smul]
    exact h
  have hm := (P.position_domain_iff_boost _ 0).mpr hd'.differentiableAt
  apply (LinearPMap.image_iff hm).mp
  exact smul_right_injective Hilbert (div_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr P.hbar_pos.ne')) (hd'.unique (P.boost_derivative_zero hm))

/-- Free evolution preserves the momentum graph without a position assumption. -/
theorem momentum_propagator_graph {ψ : Hilbert}
    (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ) :
    (P.propagator t ψ, P.propagator t (P.momentumOperator ⟨ψ, hp⟩)) ∈
      P.momentumOperator.graph := by
  let U := (P.propagator t).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : HasDerivAt (fun r => translation r (P.propagator t ψ))
      ((-Complex.I / P.hbar) • P.propagator t (P.momentumOperator ⟨ψ, hp⟩)) 0 := by
    simp_rw [← P.propagator_translation]
    rw [← _root_.map_smul]
    exact (U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (P.translation_derivative_zero hp)
  have hm := (P.momentum_domain_iff_translation _ 0).mpr hd.differentiableAt
  apply (LinearPMap.image_iff hm).mp
  exact smul_right_injective Hilbert (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr P.hbar_pos.ne')) (hd.unique (P.translation_derivative_zero hm))

theorem common_domain_iff (ψ : Hilbert) (t : ℝ) :
    P.propagator t ψ ∈ position.domain ∧ P.propagator t ψ ∈ P.momentumOperator.domain ↔
      ψ ∈ position.domain ∧ ψ ∈ P.momentumOperator.domain := by
  have h {φ : Hilbert} (hφ : φ ∈ position.domain ∧ φ ∈ P.momentumOperator.domain) (s : ℝ) :
      P.propagator s φ ∈ position.domain ∧ P.propagator s φ ∈ P.momentumOperator.domain :=
    ⟨LinearPMap.mem_domain_of_mem_graph (P.position_propagator_graph hφ.1 hφ.2 s),
      LinearPMap.mem_domain_of_mem_graph (P.momentum_propagator_graph hφ.2 s)⟩
  refine ⟨fun hw => ?_, fun hw => h hw t⟩
  simpa only [← P.propagator_add, neg_add_cancel, P.propagator_zero] using h hw (-t)

theorem mean_position_propagator {ψ : Hilbert}
    (hx : ψ ∈ position.domain) (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ) :
    Integrable id (born (P.propagator t ψ)) ∧
      (∫ x, x ∂born (P.propagator t ψ)) =
        (∫ x, x ∂born ψ) + t * (∫ p, p ∂P.measureMomentum ψ) / P.mass := by
  have hg := P.position_propagator_graph hx hp t
  have hm := LinearPMap.mem_domain_of_mem_graph hg
  refine ⟨(position_mean hm).1, ?_⟩
  rw [(position_mean hm).2, (position_mean hx).2, (P.momentum_mean hp).2]
  simp only [LinearPMap.expectedValue_eq_re_inner]
  rw [← (LinearPMap.image_iff hm).mpr hg, (P.propagator t).inner_map_map,
    inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- Ehrenfest's equations use the Born integrals and require neither
a differentiable orbit nor a Hamiltonian-domain hypothesis. -/
theorem ehrenfest {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, x ∂born (P.propagator s ψ))
      ((∫ p, p ∂P.measureMomentum (P.propagator t ψ)) / P.mass) t ∧
    HasDerivAt (fun s => ∫ p, p ∂P.measureMomentum (P.propagator s ψ)) 0 t := by
  simp_rw [fun s => (P.mean_position_propagator hx hp s).2, P.measureMomentum_propagator]
  refine ⟨?_, hasDerivAt_const _ _⟩
  simpa only [one_mul] using (((hasDerivAt_id' t).mul_const
    (∫ p, p ∂P.measureMomentum ψ)).div_const P.mass).const_add (∫ x, x ∂born ψ)

open LinearPMap (centered expectedValue covariance variance)

theorem centered_position_propagator {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ)
    (ht : P.propagator t ψ ∈ position.domain) :
    centered position ⟨_, ht⟩ =
      P.propagator t (centered position ⟨ψ, hx⟩ +
        ((t / P.mass : ℝ) : ℂ) • centered P.momentumOperator ⟨ψ, hp⟩) := by
  have hm := (P.mean_position_propagator hx hp t).2
  rw [(position_mean ht).2, (position_mean hx).2, (P.momentum_mean hp).2,
    mul_div_right_comm] at hm
  unfold centered
  rw [← (LinearPMap.image_iff ht).mpr (P.position_propagator_graph hx hp t), hm,
    Complex.ofReal_add, Complex.ofReal_mul, ← _root_.map_smul, ← _root_.map_sub]
  congr 1
  module

theorem centered_momentum_propagator {ψ : Hilbert}
    (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ)
    (ht : P.propagator t ψ ∈ P.momentumOperator.domain) :
    centered P.momentumOperator ⟨_, ht⟩ =
      P.propagator t (centered P.momentumOperator ⟨ψ, hp⟩) := by
  have hm := (P.momentum_mean ht).2
  rw [P.measureMomentum_propagator, (P.momentum_mean hp).2] at hm
  unfold centered
  rw [← (LinearPMap.image_iff ht).mpr (P.momentum_propagator_graph hp t), ← hm,
    _root_.map_sub, _root_.map_smul]

/-- The covariance evolves linearly. Its sign determines whether the wave
is initially narrowing or expanding. -/
theorem covariance_propagator {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ)
    (ht : P.propagator t ψ ∈ position.domain)
    (ht' : P.propagator t ψ ∈ P.momentumOperator.domain) :
    covariance position P.momentumOperator ⟨_, ht⟩ ht' =
      covariance position P.momentumOperator ⟨ψ, hx⟩ hp +
        t / P.mass * variance P.momentumOperator ⟨ψ, hp⟩ := by
  rw [covariance, P.centered_position_propagator hx hp, P.centered_momentum_propagator hp,
    (P.propagator t).inner_map_map, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    Complex.add_re, Complex.re_ofReal_mul, show ∀ v : Hilbert, (⟪v, v⟫).re = ‖v‖ ^ 2 from
      fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v]
  rfl

/-- The untruncated quadratic spreading law on the common domain. -/
theorem variance_propagator {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (t : ℝ)
    (ht : P.propagator t ψ ∈ position.domain) :
    variance position ⟨_, ht⟩ =
      variance position ⟨ψ, hx⟩ +
        2 * (t / P.mass) * covariance position P.momentumOperator ⟨ψ, hx⟩ hp +
        (t / P.mass) ^ 2 * variance P.momentumOperator ⟨ψ, hp⟩ := by
  simp only [LinearPMap.variance_eq_centered_norm_sq, covariance]
  rw [P.centered_position_propagator hx hp, (P.propagator t).norm_map,
    norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  change _ + 2 * ((_ : ℂ) * (_ : ℂ)).re + _ = _
  rw [Complex.re_ofReal_mul]
  ring

theorem distributionVariance_propagator {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (hn : ‖ψ‖ = 1) (t : ℝ) :
    distributionVariance (born (P.propagator t ψ)) = ENNReal.ofReal
      (variance position ⟨ψ, hx⟩ +
        2 * (t / P.mass) * covariance position P.momentumOperator ⟨ψ, hx⟩ hp +
        (t / P.mass) ^ 2 * variance P.momentumOperator ⟨ψ, hp⟩) := by
  have ht := ((P.common_domain_iff ψ t).mpr ⟨hx, hp⟩).1
  rw [position_variance ht (((P.propagator t).norm_map ψ).trans hn),
    P.variance_propagator hx hp]

/-- Two distinct times with finite position second moment suffice to
recover the momentum domain. Products of two boosts, one evolved by the
free group, give translations up to a differentiable scalar phase. -/
theorem momentum_of_two_positions {ψ : Hilbert} (hx : ψ ∈ position.domain)
    {t : ℝ} (ht : t ≠ 0) (hx' : P.propagator t ψ ∈ position.domain) :
    ψ ∈ P.momentumOperator.domain := by
  let c := P.mass / t
  let A := fun r : ℝ => P.boost (c * r)
  let f := fun r : ℝ => P.propagator (-t) (P.boost (-(c * r)) (P.propagator t ψ))
  have hc : Continuous (fun u : ℝ × Hilbert => A u.1 u.2) :=
    P.boost_jointly_continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have h₀ : ∀ v, A 0 v = v := fun v => by simp [A]
  have hm := P.mass_pos.ne'
  have he (r : ℝ) : A r (f r) =
      P.centralPhase (c * r * r / 2) • translation r ψ := by
    unfold A f
    rw [P.propagator_boost, ← P.propagator_add, neg_add_cancel, P.propagator_zero,
      show -t * -(c * r) / P.mass = r by unfold c; field_simp,
      ← P.displacement_zero_position, P.displacement_mul]
    simp
  have hd : DifferentiableAt ℝ (fun r => A r ψ) 0 := by
    have h : DifferentiableAt ℝ (fun p => P.boost p ψ) (c * 0) := by
      rw [mul_zero]
      exact (P.boost_derivative_zero hx).differentiableAt
    exact h.comp 0 (differentiableAt_id.const_mul c)
  have hf : DifferentiableAt ℝ f 0 := by
    have h : DifferentiableAt ℝ (fun p => P.boost p (P.propagator t ψ)) (-(c * 0)) := by
      rw [mul_zero, neg_zero]
      exact (P.boost_derivative_zero hx').differentiableAt
    let U := (P.propagator (-t)).toContinuousLinearEquiv.toContinuousLinearMap
    exact (U.restrictScalars ℝ).differentiableAt.comp 0
      (h.comp 0 (differentiableAt_id.const_mul c).neg)
  have hf₀ : f 0 = ψ := by
    simp [f, ← P.propagator_add]
  have hh := (unitary_action_derivative A hc h₀ hf.hasDerivAt hf₀ hd.hasDerivAt).differentiableAt
  have hphase : DifferentiableAt ℝ (fun r => P.centralPhase (-(c * r * r / 2))) 0 := by
    unfold centralPhase
    fun_prop
  have hh' := hphase.smul hh
  change DifferentiableAt ℝ (fun r => P.centralPhase (-(c * r * r / 2)) • A r (f r)) 0 at hh'
  rw [P.momentum_domain_iff_translation _ 0]
  simpa only [he, smul_smul, ← P.centralPhase_add, neg_add_cancel, P.centralPhase_zero,
    one_smul] using hh'

/-- The position second moment is finite at two distinct times precisely
for states on the common domain. -/
theorem two_positions_iff (ψ : Hilbert) {s t : ℝ} (h : s ≠ t) :
    P.propagator s ψ ∈ position.domain ∧ P.propagator t ψ ∈ position.domain ↔
      ψ ∈ position.domain ∧ ψ ∈ P.momentumOperator.domain := by
  constructor
  · rintro ⟨hs, ht⟩
    have hx : P.propagator (t - s) (P.propagator s ψ) ∈ position.domain := by
      rw [← P.propagator_add, sub_add_cancel]
      exact ht
    exact (P.common_domain_iff ψ s).mp
      ⟨hs, P.momentum_of_two_positions hs (sub_ne_zero.mpr h.symm) hx⟩
  · intro hψ
    exact ⟨((P.common_domain_iff ψ s).mpr hψ).1, ((P.common_domain_iff ψ t).mpr hψ).1⟩

/-- Observable criterion for the common domain using only two position measurements. -/
theorem two_position_variances_iff (ψ : Hilbert) {s t : ℝ} (h : s ≠ t) :
    distributionVariance (born (P.propagator s ψ)) ≠ ⊤ ∧
      distributionVariance (born (P.propagator t ψ)) ≠ ⊤ ↔
      ψ ∈ position.domain ∧ ψ ∈ P.momentumOperator.domain := by
  rw [← position_measure, ← position_measure (P.propagator t ψ),
    spectral_variance_finite_iff, spectral_variance_finite_iff, P.two_positions_iff ψ h]

private theorem spread_bound {X V C h : ℝ} (hcov : C ^ 2 + h ^ 2 ≤ X * V) (u : ℝ) :
    (u * h) ^ 2 ≤ X * (X + 2 * u * C + u ^ 2 * V) := by
  have hb := mul_le_mul_of_nonneg_left hcov (sq_nonneg u)
  linarith only [hb, sq_nonneg (X + u * C)]

include P in
private theorem position_variance_ne_zero {ψ : Hilbert} (hn : ‖ψ‖ = 1) :
    distributionVariance (born ψ) ≠ 0 := by
  intro hz
  have hu := P.heisenberg_variance hn
  rw [hz, zero_mul] at hu
  have hh := P.hbar_pos
  exact (not_lt_of_ge hu) (ENNReal.ofReal_pos.mpr (by positivity))

private theorem two_time_bound {ψ : Hilbert} (hn : ‖ψ‖ = 1) (t : ℝ) :
    ENNReal.ofReal ((t / P.mass * (P.hbar / 2)) ^ 2) ≤
      distributionVariance (born ψ) * distributionVariance (born (P.propagator t ψ)) := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hx : ψ ∈ position.domain
  · by_cases hx' : P.propagator t ψ ∈ position.domain
    · have hp := P.momentum_of_two_positions hx ht hx'
      rw [position_variance hx hn,
        position_variance hx' (((P.propagator t).norm_map ψ).trans hn),
        ← ENNReal.ofReal_mul (LinearPMap.variance_nonneg _ _), P.variance_propagator hx hp]
      exact ENNReal.ofReal_le_ofReal (spread_bound (P.full_uncertainty hx hp hn) _)
    · rw [position_variance_infinite hx', ENNReal.mul_top (P.position_variance_ne_zero hn)]
      exact le_top
  · rw [position_variance_infinite hx, ENNReal.top_mul
      (P.position_variance_ne_zero (((P.propagator t).norm_map ψ).trans hn))]
    exact le_top

/-- Preparation uncertainty for two position distributions separated by
free evolution. This compares ensembles with the same initial state,
without inserting a state update between the measurements. -/
theorem two_time_uncertainty {ψ : Hilbert} (hn : ‖ψ‖ = 1) (s t : ℝ) :
    ENNReal.ofReal (((t - s) * P.hbar / (2 * P.mass)) ^ 2) ≤
      distributionVariance (born (P.propagator s ψ)) *
        distributionVariance (born (P.propagator t ψ)) := by
  have h := P.two_time_bound (((P.propagator s).norm_map ψ).trans hn) (t - s)
  rw [← P.propagator_add, sub_add_cancel,
    show (t - s) / P.mass * (P.hbar / 2) = (t - s) * P.hbar / (2 * P.mass) by ring] at h
  exact h

end QM.Wave.FreeParticle
