module

public import QM.Wave.Uncertainty
public import QM.Wave.Packet

/-!
# Kinetic energy and momentum

The maximal free Hamiltonian has exactly the domain of the square of momentum.
It agrees there with P²/(2m). On a Schwartz function this is the familiar
second derivative in position space. We also calculate the mean energy, mean
momentum and momentum variance of the prepared packet at arbitrary times.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set LinearPMap SchwartzMap
open scoped ComplexInnerProductSpace

namespace QM.Wave.FreeParticle

variable (P : FreeParticle)

theorem fourier_momentum_ae {ψ : Hilbert} (hψ : ψ ∈ P.momentumOperator.domain) :
    fourier (P.momentumOperator ⟨ψ, hψ⟩) =ᵐ[volume]
      fun k => (P.momentum k : ℂ) * fourier ψ k := by
  change fourier (fourier.symm (diagonal P.momentum ⟨fourier ψ, hψ⟩)) =ᵐ[volume] _
  rw [fourier.apply_symm_apply]
  exact diagonal_apply_ae _ _

theorem fourier_momentum_sq_ae {ψ : Hilbert} (hψ : ψ ∈ P.momentumOperator.domain)
    (h₂ : P.momentumOperator ⟨ψ, hψ⟩ ∈ P.momentumOperator.domain) :
    fourier (P.momentumOperator ⟨_, h₂⟩) =ᵐ[volume]
      fun k => ((P.momentum k ^ 2 : ℝ) : ℂ) * fourier ψ k := by
  refine (P.fourier_momentum_ae h₂).trans ?_
  filter_upwards [P.fourier_momentum_ae hψ] with k hk
  rw [hk, Complex.ofReal_pow, sq, mul_assoc]

private theorem mem_hamiltonian_iff_weighted (ψ : Hilbert) :
    ψ ∈ P.hamiltonian.op.domain ↔
      MemLp (fun k => ((P.momentum k ^ 2 : ℝ) : ℂ) * fourier ψ k) 2 volume := by
  rw [P.mem_hamiltonian_domain_iff]
  let c := ((2 * P.mass : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos zero_lt_two P.mass_pos).ne'
  constructor
  · intro h
    refine (h.const_mul c).ae_eq (Eventually.of_forall fun k => ?_)
    rw [energy, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hc]
  · intro h
    refine (h.const_mul c⁻¹).ae_eq (Eventually.of_forall fun k => ?_)
    change c⁻¹ * (((P.momentum k ^ 2 : ℝ) : ℂ) * fourier ψ k) = (P.energy k : ℂ) * fourier ψ k
    rw [energy, Complex.ofReal_div, div_eq_inv_mul, mul_assoc]

/-- Exact equality of domains. In particular the fourth momentum moment
controls the second, with no differentiability hypothesis on a representative. -/
theorem mem_hamiltonian_iff_momentum_sq (ψ : Hilbert) :
    ψ ∈ P.hamiltonian.op.domain ↔ ∃ hψ : ψ ∈ P.momentumOperator.domain,
      P.momentumOperator ⟨ψ, hψ⟩ ∈ P.momentumOperator.domain := by
  rw [P.mem_hamiltonian_iff_weighted]
  constructor
  · intro h
    have hm : ψ ∈ P.momentumOperator.domain := by
      rw [P.mem_momentum_domain_iff]
      refine ((Lp.memLp (fourier ψ)).norm.add h.norm).mono'
        ((Complex.continuous_ofReal.comp P.momentum_continuous).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun k => ?_)
      simp only [Pi.add_apply, Complex.ofReal_pow, norm_mul, norm_pow]
      have hbound : ‖(P.momentum k : ℂ)‖ ≤ 1 + ‖(P.momentum k : ℂ)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(P.momentum k : ℂ)‖ - 1)]
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hbound
        (norm_nonneg (fourier ψ k))
    refine ⟨hm, P.mem_momentum_domain_iff.mpr (h.ae_eq ?_)⟩
    filter_upwards [P.fourier_momentum_ae hm] with k hk
    rw [hk, Complex.ofReal_pow, sq, mul_assoc]
  · rintro ⟨hψ, h₂⟩
    exact (Lp.memLp _).ae_eq (P.fourier_momentum_sq_ae hψ h₂)

/-- Operator equality on the domain identified above. -/
theorem hamiltonian_eq_momentum_sq {ψ : Hilbert} (hψ : ψ ∈ P.momentumOperator.domain)
    (h₂ : P.momentumOperator ⟨ψ, hψ⟩ ∈ P.momentumOperator.domain) :
    P.hamiltonian.op ⟨ψ, (P.mem_hamiltonian_iff_momentum_sq ψ).mpr ⟨hψ, h₂⟩⟩ =
      ((2 * P.mass : ℝ) : ℂ)⁻¹ • P.momentumOperator ⟨_, h₂⟩ := by
  apply fourier.injective
  rw [_root_.map_smul]
  apply Lp.ext
  refine (P.fourier_hamiltonian_ae _).trans ?_
  filter_upwards [P.fourier_momentum_sq_ae hψ h₂,
    Lp.coeFn_smul ((2 * P.mass : ℝ) : ℂ)⁻¹ (fourier (P.momentumOperator ⟨_, h₂⟩))]
    with k h₁ h₃
  rw [h₃, Pi.smul_apply, h₁, smul_eq_mul, energy, Complex.ofReal_div, div_eq_inv_mul, mul_assoc]

theorem momentum_twice_mem (f : 𝓢(ℝ, ℂ)) :
    P.momentumOperator ⟨f.toLp 2 volume, P.momentum_mem_schwartz f⟩ ∈ P.momentumOperator.domain := by
  rw [P.momentum_schwartz]
  exact P.momentum_mem_schwartz _

theorem hamiltonian_mem_schwartz (f : 𝓢(ℝ, ℂ)) : f.toLp 2 volume ∈ P.hamiltonian.op.domain :=
  (P.mem_hamiltonian_iff_momentum_sq _).mpr
    ⟨P.momentum_mem_schwartz f, P.momentum_twice_mem f⟩

/-- Kinetic energy is the position-space second derivative with the physical
sign and units. The input is a Schwartz representative. -/
theorem kinetic_schwartz (f : 𝓢(ℝ, ℂ)) :
    ⇑(P.hamiltonian.op ⟨f.toLp 2 volume, P.hamiltonian_mem_schwartz f⟩) =ᵐ[volume]
      fun x => -(P.hbar : ℂ) ^ 2 / (2 * P.mass) * deriv (deriv f) x := by
  have hpp : P.momentumOperator ⟨_, P.momentum_twice_mem f⟩ =
      (P.momentumSchwartz (P.momentumSchwartz f)).toLp 2 volume := by
    symm
    apply (LinearPMap.image_iff (P.momentum_twice_mem f)).mpr
    rw [P.momentum_schwartz]
    exact P.momentum_schwartz_graph _
  rw [P.hamiltonian_eq_momentum_sq (P.momentum_mem_schwartz f) (P.momentum_twice_mem f), hpp]
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [(P.momentumSchwartz (P.momentumSchwartz f)).coeFn_toLp two_ne_zero volume]
    with x hx
  have hd : deriv (P.momentumSchwartz f) x =
      (-Complex.I * P.hbar) * deriv (deriv f) x :=
    deriv_const_smul _ (SchwartzMap.derivCLM ℂ ℂ f).differentiableAt
  rw [Pi.smul_apply, hx, smul_eq_mul, P.momentumSchwartz_apply, hd,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    _ = Complex.I ^ 2 * (P.hbar : ℂ) ^ 2 / (2 * P.mass) * deriv (deriv f) x := by ring
    _ = _ := by rw [Complex.I_sq, neg_one_mul]

/-! ## Moments of the finite-band packet -/

theorem propagator_mem_momentum {ψ : Hilbert} (hψ : ψ ∈ P.momentumOperator.domain) (t : ℝ) :
    P.propagator t ψ ∈ P.momentumOperator.domain := by
  rw [P.mem_momentum_domain_iff, P.fourier_propagator]
  refine (P.evolve_memLp t (P.mem_momentum_domain_iff.mp hψ)).ae_eq ?_
  filter_upwards [P.frequencyFlow_ae t (fourier ψ)] with k hk
  simp only [hk, evolve, mul_left_comm]

theorem packet_pairing {K : ℝ} (hK : 0 < K) (t : ℝ) {g : ℝ → ℝ} {χ : Hilbert}
    (hχ : fourier χ =ᵐ[volume] fun k =>
      (g k : ℂ) * fourier (P.propagator t (packet K)) k) :
    (⟪P.propagator t (packet K), χ⟫).re = (∫ k in (0 : ℝ)..K, g k) / K := by
  have h : ⟪P.propagator t (packet K), χ⟫ =
      ∫ k, (((Icc 0 K).indicator (fun k => g k * K⁻¹) k : ℝ) : ℂ) := by
    rw [← fourier.inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hχ, P.frequencyFlow_ae t (bandVector K), bandVector_ae K]
      with k h₁ h₂ h₃
    rw [h₁, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      P.fourier_propagator, fourier_packet, h₂, P.norm_evolve, h₃, band_density hK]
    by_cases hk : k ∈ Icc 0 K <;> simp [hk]
  rw [h, integral_complex_ofReal, Complex.ofReal_re, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hK.le,
    intervalIntegral.integral_mul_const, div_eq_mul_inv]

theorem packet_mean_momentum {K : ℝ} (hK : 0 < K) (t : ℝ) :
    expectedValue P.momentumOperator
      ⟨_, P.propagator_mem_momentum (P.packet_mem_momentum_domain K) t⟩ =
      Real.pi * P.hbar * K := by
  rw [expectedValue_eq_re_inner,
    P.packet_pairing hK t (P.fourier_momentum_ae
      (P.propagator_mem_momentum (P.packet_mem_momentum_domain K) t))]
  change (∫ k in (0 : ℝ)..K, 2 * Real.pi * P.hbar * k) / K = _
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  field_simp

theorem packet_mean_energy {K : ℝ} (hK : 0 < K) (t : ℝ) :
    expectedValue P.hamiltonian.op
      ⟨_, P.propagator_mem_domain (P.packet_mem_hamiltonian_domain K) t⟩ =
      (2 * Real.pi * P.hbar * K) ^ 2 / (6 * P.mass) := by
  rw [expectedValue_eq_re_inner,
    P.packet_pairing hK t (P.fourier_hamiltonian_ae
      (P.propagator_mem_domain (P.packet_mem_hamiltonian_domain K) t))]
  have hg (k : ℝ) : P.energy k = ((2 * Real.pi * P.hbar) ^ 2 / (2 * P.mass)) * k ^ 2 := by
    unfold energy momentum
    ring
  simp_rw [hg]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hm := P.mass_pos
  norm_num
  field_simp
  ring

theorem packet_momentum_variance {K : ℝ} (hK : 0 < K) (t : ℝ) :
    variance P.momentumOperator
      ⟨_, P.propagator_mem_momentum (P.packet_mem_momentum_domain K) t⟩ =
      (2 * Real.pi * P.hbar * K) ^ 2 / 12 := by
  obtain ⟨hψ, h₂⟩ := (P.mem_hamiltonian_iff_momentum_sq _).mp
    (P.propagator_mem_domain (P.packet_mem_hamiltonian_domain K) t)
  have hn : ‖P.propagator t (packet K)‖ = 1 := by
    rw [(P.propagator t).norm_map, norm_packet hK]
  rw [variance_eq_re_inner_sub_expectedValue_sq P.momentumOperator
      (LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint)
      ⟨_, hψ⟩ h₂ hn,
    P.packet_pairing hK t (P.fourier_momentum_sq_ae hψ h₂), P.packet_mean_momentum hK t]
  simp only [momentum, mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  field_simp
  ring

end QM.Wave.FreeParticle

namespace QM.Wave

/-! ## A normalized state outside the position domain -/

/-- Sharp band edges give a finite momentum variance but an infinite second
position moment. In particular the Schwartz uncertainty proof cannot take
this state as input. -/
theorem packet_not_mem_position {K : ℝ} (hK : 0 < K) :
    packet K ∉ position.domain := by
  intro h
  exact packet_position_not_memLp hK
    (mem_diagonal_iff.mp (show packet K ∈ (diagonal id).domain from h))

/-- The inverse Fourier transform of this state instead lies outside the
momentum domain. -/
theorem FreeParticle.inverse_packet_not_mem_momentum (P : FreeParticle)
    {K : ℝ} (hK : 0 < K) : fourier.symm (packet K) ∉ P.momentumOperator.domain := by
  intro h
  rw [P.mem_momentum_domain_iff, fourier.apply_symm_apply] at h
  apply packet_not_mem_position hK
  apply mem_diagonal_iff.mpr
  let c := ((2 * Real.pi * P.hbar : ℝ) : ℂ)
  have hc : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) P.hbar_pos).ne'
  refine (h.const_mul c⁻¹).ae_eq (Eventually.of_forall fun k => ?_)
  rw [FreeParticle.momentum, Complex.ofReal_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]
  rfl

theorem FreeParticle.inverse_packet_not_mem_hamiltonian (P : FreeParticle)
    {K : ℝ} (hK : 0 < K) : fourier.symm (packet K) ∉ P.hamiltonian.op.domain := by
  intro h
  obtain ⟨hψ, _⟩ := (P.mem_hamiltonian_iff_momentum_sq _).mp h
  exact P.inverse_packet_not_mem_momentum hK hψ

end QM.Wave
