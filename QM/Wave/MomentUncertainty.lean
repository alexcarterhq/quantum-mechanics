module

public import QM.Wave.WeakCCR
public import QM.Wave.ContinuousSpectrum
public import QM.Wave.Gaussian

/-!
# Uncertainty as a statement about the two Born measures

The quadratic errors are extended nonnegative integrals. An infinite second
moment is recorded as infinity. This gives a bound for every unit vector
and every choice of reference position and momentum. No operator domains
occur in the final inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open LinearPMap (expectedValue expectedValue_eq_inner variance variance_nonneg
  variance_eq_norm_sq_sub_expectedValue_sq covariance)
open scoped ComplexInnerProductSpace ENNReal

namespace QM.Wave

/-- The second moment of an outcome about an arbitrary reference value. -/
def quadraticMoment (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((x - a) ^ 2) ∂μ

private theorem shifted_memLp_iff (ψ : Hilbert) (g : ℝ → ℝ) (a : ℝ) :
    MemLp (fun x => ((g x - a : ℝ) : ℂ) * ψ x) 2 volume ↔
      MemLp (fun x => (g x : ℂ) * ψ x) 2 volume := by
  constructor
  · intro h
    refine (h.add ((Lp.memLp ψ).const_mul (a : ℂ))).ae_eq (Eventually.of_forall fun x => ?_)
    simp [sub_mul]
  · intro h
    refine (h.sub ((Lp.memLp ψ).const_mul (a : ℂ))).ae_eq (Eventually.of_forall fun x => ?_)
    simp [sub_mul]

/-- The weighted norm computes the actual integral, for an arbitrary
measurable real multiplier. -/
theorem born_second_moment {ψ χ : Hilbert} {g : ℝ → ℝ} (hg : Measurable g)
    (he : χ =ᵐ[volume] fun x => (g x : ℂ) * ψ x) :
    (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂born ψ) = ENNReal.ofReal (‖χ‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable χ)).mp (Lp.memLp χ)
  rw [← born_mass χ, born_real (Lp.memLp χ) MeasurableSet.univ, setIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _),
    born, lintegral_withDensity_eq_lintegral_mul₀
      ((Lp.aestronglyMeasurable ψ).norm.aemeasurable.pow_const 2).ennreal_ofReal
      (hg.pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  simp only [Pi.mul_apply, hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

theorem position_moment_finite (ψ : Hilbert) (a : ℝ) :
    quadraticMoment (born ψ) a ≠ ⊤ ↔ ψ ∈ position.domain := by
  rw [quadraticMoment, born_second_moment_iff ψ (g := fun x => x - a)
    (measurable_id.sub measurable_const)]
  exact (shifted_memLp_iff ψ id a).trans mem_diagonal_iff.symm

theorem position_moment_norm {ψ : Hilbert} (hx : ψ ∈ position.domain) (a : ℝ) :
    quadraticMoment (born ψ) a =
      ENNReal.ofReal (‖position ⟨ψ, hx⟩ - (a : ℂ) • ψ‖ ^ 2) := by
  apply born_second_moment (g := fun x => x - a) (measurable_id.sub measurable_const)
  have he : position ⟨ψ, hx⟩ =ᵐ[volume] fun x => (x : ℂ) * ψ x :=
    diagonal_apply_ae (g := id) ψ hx
  filter_upwards [Lp.coeFn_sub (position ⟨ψ, hx⟩) ((a : ℂ) • ψ),
    Lp.coeFn_smul (a : ℂ) ψ, he] with x h₁ h₂ h₃
  simp only [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, smul_eq_mul, Complex.ofReal_sub, sub_mul]

namespace FreeParticle

variable (P : FreeParticle)

theorem momentum_moment_integral (ψ : Hilbert) (b : ℝ) :
    quadraticMoment (P.measureMomentum ψ) b =
      ∫⁻ k, ENNReal.ofReal ((P.momentum k - b) ^ 2) ∂born (fourier ψ) := by
  rw [quadraticMoment, measureMomentum, momentumLaw]
  exact lintegral_map ((measurable_id.sub measurable_const).pow_const 2).ennreal_ofReal
    P.momentum_continuous.measurable

theorem momentum_moment_finite (ψ : Hilbert) (b : ℝ) :
    quadraticMoment (P.measureMomentum ψ) b ≠ ⊤ ↔ ψ ∈ P.momentumOperator.domain := by
  rw [P.momentum_moment_integral, P.mem_momentum_domain_iff]
  exact (born_second_moment_iff (fourier ψ) (P.momentum_continuous.measurable.sub
    measurable_const)).trans (shifted_memLp_iff (fourier ψ) P.momentum b)

theorem momentum_moment_norm {ψ : Hilbert} (hp : ψ ∈ P.momentumOperator.domain) (b : ℝ) :
    quadraticMoment (P.measureMomentum ψ) b =
      ENNReal.ofReal (‖P.momentumOperator ⟨ψ, hp⟩ - (b : ℂ) • ψ‖ ^ 2) := by
  rw [P.momentum_moment_integral, ← fourier.norm_map, map_sub, map_smul]
  apply born_second_moment (g := fun k => P.momentum k - b)
    (P.momentum_continuous.measurable.sub measurable_const)
  filter_upwards [Lp.coeFn_sub (fourier (P.momentumOperator ⟨ψ, hp⟩)) ((b : ℂ) • fourier ψ),
    Lp.coeFn_smul (b : ℂ) (fourier ψ), P.fourier_momentum_ae hp] with k h₁ h₂ h₃
  simp only [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, smul_eq_mul, Complex.ofReal_sub, sub_mul]

end FreeParticle

/-- Bias and intrinsic variance contribute additively to the mean squared error. -/
theorem variance_bias {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (ht : T.IsSymmetric) (ψ : T.domain) (hn : ‖(ψ : H)‖ = 1) (a : ℝ) :
    ‖T ψ - (a : ℂ) • (ψ : H)‖ ^ 2 = variance T ψ + (expectedValue T ψ - a) ^ 2 := by
  have h : ⟪T ψ, (ψ : H)⟫ = (expectedValue T ψ : ℂ) :=
    (ht ψ ψ).trans (expectedValue_eq_inner T ht ψ)
  rw [variance_eq_norm_sq_sub_expectedValue_sq T ht ψ hn, norm_sub_sq (𝕜 := ℂ),
    inner_smul_right, h, ← Complex.ofReal_mul, norm_smul, hn, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change ‖T ψ‖ ^ 2 - 2 * (a * expectedValue T ψ) + a ^ 2 = _
  ring

private theorem nonzero_of_empty_point_spectrum {T : Hilbert →ₗ.[ℂ] Hilbert}
    (ht : T.pointSpectrum = ∅) (ψ : T.domain) (hn : ‖(ψ : Hilbert)‖ = 1) (a : ℝ) :
    ENNReal.ofReal (‖T ψ - (a : ℂ) • (ψ : Hilbert)‖ ^ 2) ≠ 0 := by
  intro hz
  have hs := le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (sq_nonneg _)
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
  have hne : (ψ : Hilbert) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hm : (a : ℂ) ∈ T.pointSpectrum := (mem_pointSpectrum_iff _ _).mpr ⟨ψ, hne, he⟩
  rw [ht] at hm
  exact hm

theorem position_moment_ne_zero {ψ : Hilbert} (hn : ‖ψ‖ = 1) (a : ℝ) :
    quadraticMoment (born ψ) a ≠ 0 := by
  intro hz
  have hx := (position_moment_finite ψ a).mp (by rw [hz]; exact ENNReal.zero_ne_top)
  rw [position_moment_norm hx] at hz
  exact nonzero_of_empty_point_spectrum position_no_eigenvalues ⟨ψ, hx⟩ hn a hz

namespace FreeParticle

variable (P : FreeParticle)

theorem momentum_moment_ne_zero {ψ : Hilbert} (hn : ‖ψ‖ = 1) (b : ℝ) :
    quadraticMoment (P.measureMomentum ψ) b ≠ 0 := by
  intro hz
  have hp := (P.momentum_moment_finite ψ b).mp (by rw [hz]; exact ENNReal.zero_ne_top)
  rw [P.momentum_moment_norm hp] at hz
  exact nonzero_of_empty_point_spectrum P.momentum_no_eigenvalues ⟨ψ, hp⟩ hn b hz

/-- The Heisenberg inequality for the measured distributions, with arbitrary
centers. This includes all normalized states, also when a second moment diverges. -/
theorem heisenberg_born {ψ : Hilbert} (hn : ‖ψ‖ = 1) (a b : ℝ) :
    ENNReal.ofReal ((P.hbar / 2) ^ 2) ≤
      quadraticMoment (born ψ) a * quadraticMoment (P.measureMomentum ψ) b := by
  by_cases hx : ψ ∈ position.domain
  · by_cases hp : ψ ∈ P.momentumOperator.domain
    · rw [position_moment_norm hx, P.momentum_moment_norm hp, ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ ((P.full_uncertainty hx hp hn).trans ?_)
      · exact le_add_of_nonneg_left (sq_nonneg _)
      rw [variance_bias position (LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint)
          ⟨ψ, hx⟩ hn a,
        variance_bias P.momentumOperator
          (LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint) ⟨ψ, hp⟩ hn b]
      exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (sq_nonneg _)) (variance_nonneg _ _)
        (add_nonneg (variance_nonneg _ _) (sq_nonneg _))
    · have hi := not_ne_iff.mp (mt (P.momentum_moment_finite ψ b).mp hp)
      rw [hi, ENNReal.mul_top (position_moment_ne_zero hn a)]
      exact le_top
  · have hi := not_ne_iff.mp (mt (position_moment_finite ψ a).mp hx)
    rw [hi, ENNReal.top_mul (P.momentum_moment_ne_zero hn b)]
    exact le_top

end FreeParticle

/-! ## Means and variances of measured outcomes -/

/-- Extended variance is the least possible quadratic moment about a reference
value. This definition also covers distributions without a finite mean. -/
def distributionVariance (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ a : ℝ, quadraticMoment μ a

/-- For a real multiplier whose action belongs to L², the expectation is a
genuine integrable first moment under the Born law. -/
theorem born_first_moment {ψ χ : Hilbert} {g : ℝ → ℝ}
    (he : χ =ᵐ[volume] fun x => (g x : ℂ) * ψ x) :
    Integrable g (born ψ) ∧ (∫ x, g x ∂born ψ) = (⟪ψ, χ⟫).re := by
  let ρ := fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)
  have hm : AEMeasurable ρ volume :=
    ((Lp.aestronglyMeasurable ψ).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, ρ x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have ha : (fun x => (ρ x).toReal • g x) =ᵐ[volume] fun x => (⟪ψ x, χ x⟫).re := by
    filter_upwards [he] with x hx
    rw [RCLike.inner_apply, hx, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [ρ, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  have hi := L2.integrable_inner (𝕜 := ℂ) ψ χ
  constructor
  · exact (integrable_withDensity_iff_integrable_smul₀' hm hf).mpr (hi.re.congr ha.symm)
  · rw [born, integral_withDensity_eq_integral_toReal_smul₀ hm hf, L2.inner_def]
    exact (integral_congr_ae ha).trans (integral_re hi)

theorem position_mean {ψ : Hilbert} (hx : ψ ∈ position.domain) :
    Integrable id (born ψ) ∧ (∫ x, x ∂born ψ) = expectedValue position ⟨ψ, hx⟩ :=
  born_first_moment (g := id) (diagonal_apply_ae (g := id) ψ hx)

private theorem variance_minimizer {μ : Measure ℝ} {m v : ℝ}
    (h : ∀ a, quadraticMoment μ a = ENNReal.ofReal (v + (m - a) ^ 2)) :
    distributionVariance μ = quadraticMoment μ m := by
  refine le_antisymm (iInf_le _ m) (le_iInf fun a => ?_)
  rw [h, h, sub_self, zero_pow two_ne_zero, add_zero]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

/-- On the position domain the integral variance equals the operator variance. -/
theorem position_variance {ψ : Hilbert} (hx : ψ ∈ position.domain) (hn : ‖ψ‖ = 1) :
    distributionVariance (born ψ) = ENNReal.ofReal (variance position ⟨ψ, hx⟩) := by
  have he (a : ℝ) : quadraticMoment (born ψ) a =
      ENNReal.ofReal (variance position ⟨ψ, hx⟩ + (expectedValue position ⟨ψ, hx⟩ - a) ^ 2) := by
    rw [position_moment_norm hx, variance_bias position
      (LinearPMap.IsSelfAdjoint.isSymmetric position_selfAdjoint) _ hn]
  rw [variance_minimizer he, he, sub_self, zero_pow two_ne_zero, add_zero]

theorem position_variance_infinite {ψ : Hilbert} (hx : ψ ∉ position.domain) :
    distributionVariance (born ψ) = ⊤ := by
  have h (a : ℝ) := not_ne_iff.mp (mt (position_moment_finite ψ a).mp hx)
  simp [distributionVariance, h]

namespace FreeParticle

variable (P : FreeParticle)

theorem momentum_mean {ψ : Hilbert} (hp : ψ ∈ P.momentumOperator.domain) :
    Integrable id (P.measureMomentum ψ) ∧
      (∫ p, p ∂P.measureMomentum ψ) = expectedValue P.momentumOperator ⟨ψ, hp⟩ := by
  have h := born_first_moment (P.fourier_momentum_ae hp)
  rw [fourier.inner_map_map] at h
  unfold measureMomentum momentumLaw
  rw [integrable_map_measure measurable_id.aestronglyMeasurable
      P.momentum_continuous.measurable.aemeasurable,
    integral_map (f := fun p : ℝ => p) P.momentum_continuous.measurable.aemeasurable
      measurable_id.aestronglyMeasurable]
  exact h

theorem momentum_variance {ψ : Hilbert} (hp : ψ ∈ P.momentumOperator.domain) (hn : ‖ψ‖ = 1) :
    distributionVariance (P.measureMomentum ψ) =
      ENNReal.ofReal (variance P.momentumOperator ⟨ψ, hp⟩) := by
  have he (b : ℝ) : quadraticMoment (P.measureMomentum ψ) b =
      ENNReal.ofReal (variance P.momentumOperator ⟨ψ, hp⟩ +
        (expectedValue P.momentumOperator ⟨ψ, hp⟩ - b) ^ 2) := by
    rw [P.momentum_moment_norm hp, variance_bias P.momentumOperator
      (LinearPMap.IsSelfAdjoint.isSymmetric P.momentumOperator_selfAdjoint) _ hn]
  rw [variance_minimizer he, he, sub_self, zero_pow two_ne_zero, add_zero]

theorem momentum_variance_infinite {ψ : Hilbert} (hp : ψ ∉ P.momentumOperator.domain) :
    distributionVariance (P.measureMomentum ψ) = ⊤ := by
  have h (b : ℝ) := not_ne_iff.mp (mt (P.momentum_moment_finite ψ b).mp hp)
  simp [distributionVariance, h]

/-- The variance product for any normalized input, using only its two
probability measures. A finite mean is unnecessary. -/
theorem heisenberg_variance {ψ : Hilbert} (hn : ‖ψ‖ = 1) :
    ENNReal.ofReal ((P.hbar / 2) ^ 2) ≤
      distributionVariance (born ψ) * distributionVariance (P.measureMomentum ψ) := by
  have hx : ∃ a, distributionVariance (born ψ) = quadraticMoment (born ψ) a := by
    by_cases h : ψ ∈ position.domain
    · refine ⟨expectedValue position ⟨ψ, h⟩, ?_⟩
      rw [position_variance h hn, position_moment_norm h]
      rfl
    · exact ⟨0, (position_variance_infinite h).trans
        (not_ne_iff.mp (mt (position_moment_finite ψ 0).mp h)).symm⟩
  have hp : ∃ b, distributionVariance (P.measureMomentum ψ) =
      quadraticMoment (P.measureMomentum ψ) b := by
    by_cases h : ψ ∈ P.momentumOperator.domain
    · refine ⟨expectedValue P.momentumOperator ⟨ψ, h⟩, ?_⟩
      rw [P.momentum_variance h hn, P.momentum_moment_norm h]
      rfl
    · exact ⟨0, (P.momentum_variance_infinite h).trans
        (not_ne_iff.mp (mt (P.momentum_moment_finite ψ 0).mp h)).symm⟩
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hp
  rw [ha, hb]
  exact P.heisenberg_born hn a b

/-- Equality is attained by the normalized Gaussian of *any* positive width. -/
theorem gaussian_heisenberg_variance {σ : ℝ} (hσ : 0 < σ) :
    distributionVariance (born (P.gaussian hσ)) *
      distributionVariance (P.measureMomentum (P.gaussian hσ)) =
        ENNReal.ofReal ((P.hbar / 2) ^ 2) := by
  rw [position_variance (P.gaussianModel hσ).ground_mem_position (P.norm_gaussian hσ),
    P.momentum_variance (P.gaussianModel hσ).ground_mem_momentum (P.norm_gaussian hσ),
    ← ENNReal.ofReal_mul (variance_nonneg _ _), ← LinearPMap.standardDeviation_sq,
    ← LinearPMap.standardDeviation_sq, ← mul_pow, P.gaussian_uncertainty hσ]

end FreeParticle
end QM.Wave
