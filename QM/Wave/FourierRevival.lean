module

public import QM.Wave.Revival
public import QM.Coherent.Displacement

/-!
# Phase-space rotation and the oscillator as a Fourier transformer

We prove the displacement covariance of the oscillator at every time
by evolving coherent states, then extending from their dense linear span.
At one quarter period, position gives the initial momentum divided by mω
and momentum gives the initial position multiplied by −mω. The statements
refer to complete Borel probability laws. They apply even when neither
of these observables has finite variance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped FourierTransform ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave

namespace FreeParticle

variable (P : FreeParticle)

/-- A bounded wavefunction nonzero almost everywhere is cyclic for the
momentum boosts. The Fourier transform of a product detects every vector
orthogonal to the boosted family. -/
theorem boost_span (g : Hilbert) (hne : ∀ᵐ x ∂volume, g x ≠ 0)
    {C : ℝ} (hb : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    (Submodule.span ℂ (Set.range fun p => P.boost p g)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  have ho (p : ℝ) : ⟪ψ, P.boost p g⟫ = 0 :=
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp hψ _ (Submodule.subset_span (Set.mem_range_self p)))
  let F := fun x : ℝ => ⟪ψ x, g x⟫
  have hi : Integrable F := L2.integrable_inner (𝕜 := ℂ) ψ g
  have h₂ : MemLp F 2 volume := by
    refine (Lp.memLp ψ).of_le_mul (c := C) hi.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    exact (norm_inner_le_norm (𝕜 := ℂ) (ψ x) (g x)).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have hz : 𝓕 F = 0 := by
    funext k
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply, ← ho (P.momentum (-k)),
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [P.boost_ae (P.momentum (-k)) g] with x hx
    rw [hx, ← smul_eq_mul (P.centralPhase (P.momentum (-k) * x)), inner_smul_right, centralPhase]
    have hh := P.hbar_pos.ne'
    rw [show P.momentum (-k) * x / P.hbar = -2 * Real.pi * x * k by
      unfold momentum
      field_simp]
    rfl
  have hF : F =ᵐ[volume] 0 := by
    apply (eLpNorm_eq_zero_iff (p := 2) two_ne_zero).mp
    rw [← plancherel hi h₂, hz, eLpNorm_zero]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hF, hne] with x hx hx'
  change ⟪ψ x, g x⟫ = 0 at hx
  simpa [RCLike.inner_apply, hx'] using hx

end FreeParticle

namespace Oscillator

variable (Q : Oscillator)

/-- The boosted ground states already span densely. -/
theorem boosted_ground_complete :
    (Submodule.span ℂ (Set.range fun p => Q.boost p Q.ground)).topologicalClosure = ⊤ := by
  let b := 1 / Real.sqrt (Real.sqrt Real.pi * Q.reference.ξ)
  have hb : 0 < b := one_div_pos.mpr
    (Real.sqrt_pos.mpr (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) Q.reference.ξ_pos))
  have he (x : ℝ) :
      Q.mode 0 x = (b : ℂ) * (Real.exp (-x ^ 2 / (2 * Q.reference.ξ ^ 2)) : ℂ) := by
    rw [mode, Q.reference.eigenfunction_zero]
    unfold b
    push_cast
    rfl
  apply Q.toFreeParticle.boost_span Q.ground (C := b)
  · filter_upwards [Q.mode_ae 0] with x hx
    rw [ground, hx, he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  · filter_upwards [Q.mode_ae 0] with x hx
    rw [ground, hx, he, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))

/-- The coherent states in the oscillator representation form a total
family. No orthogonality of the different coherent states is assumed. -/
theorem coherent_complete :
    (Submodule.span ℂ (Set.range (Coherent.inBasis Q.system.modes))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← Q.boosted_ground_complete]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨0, p / (2 * Q.momentumWidth)⟩, ?_⟩
  rw [Coherent.displaced_ground]
  simp only [Coherent.offset, Coherent.kick, mul_zero,
    mul_div_cancel₀ _ (mul_pos zero_lt_two Q.momentumWidth_pos).ne',
    FreeParticle.displacement_zero_position]

/-- The unitary spectral propagator of the oscillator. -/
abbrev evolution (t : ℝ) : Hilbert →L[ℂ] Hilbert :=
  Spectral.evolve Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale t

theorem evolution_inner (t : ℝ) (ψ φ : Hilbert) :
    ⟪Q.evolution t ψ, Q.evolution t φ⟫ = ⟪ψ, φ⟫ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary
    (Spectral.unitary Q.hamiltonian.op Q.hamiltonian.isSelfAdjoint_op Q.actionScale t) ψ φ

/-- The evolution obtained from the full self-adjoint Hamiltonian agrees
with the coherent-state solution, including its absolute phase. -/
theorem evolve_coherent (t : ℝ) (α : ℂ) :
    Q.evolution t (Coherent.inBasis Q.system.modes α) = Coherent.wave Q α t := by
  apply Q.system.modes.repr.injective
  apply lp.ext
  funext n
  rw [evolution, Q.system.evolve_coefficient, Coherent.wave,
    Coherent.orbitInBasis_coeff, Coherent.orbit, Coherent.flow_apply,
    Coherent.inBasis_coeff, Coherent.state_apply, Q.system_level]
  have hh := Complex.ofReal_ne_zero.mpr Q.hbar_pos.ne'
  congr 1
  unfold Spectral.phase Coherent.phase energy Coherent.frequency
  change Complex.exp ((-Complex.I / (Q.hbar : ℂ) * _) * _) = _
  congr 1
  push_cast
  field_simp

/-- Classical phase-space rotation in position and momentum coordinates. -/
def rotateX (t a p : ℝ) : ℝ :=
  a * Real.cos (Q.omega * t) + p / (Q.mass * Q.omega) * Real.sin (Q.omega * t)

def rotateP (t a p : ℝ) : ℝ :=
  p * Real.cos (Q.omega * t) - Q.mass * Q.omega * a * Real.sin (Q.omega * t)

theorem rotate_area (t a p b q : ℝ) :
    Q.rotateP t a p * Q.rotateX t b q - Q.rotateP t b q * Q.rotateX t a p = p * b - q * a := by
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  calc
    _ = (p * b - q * a) * (Real.sin (Q.omega * t) ^ 2 + Real.cos (Q.omega * t) ^ 2) := by
      unfold rotateP rotateX
      field_simp
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem rotateX_add (t a p b q : ℝ) :
    Q.rotateX t (a + b) (p + q) = Q.rotateX t a p + Q.rotateX t b q := by
  unfold rotateX
  ring

theorem rotateP_add (t a p b q : ℝ) :
    Q.rotateP t (a + b) (p + q) = Q.rotateP t a p + Q.rotateP t b q := by
  unfold rotateP
  ring

theorem evolve_displaced_ground (t a p : ℝ) :
    Q.evolution t (Q.displacement a p Q.ground) =
      Coherent.phase (Q.omega / 2) t •
        Q.displacement (Q.rotateX t a p) (Q.rotateP t a p) Q.ground := by
  let α : ℂ := ⟨a / (2 * Q.positionWidth), p / (2 * Q.momentumWidth)⟩
  have hα : Coherent.inBasis Q.system.modes α = Q.displacement a p Q.ground := by
    rw [Coherent.displaced_ground]
    simp only [Coherent.offset, Coherent.kick, α,
      mul_div_cancel₀ _ (mul_pos zero_lt_two Q.positionWidth_pos).ne',
      mul_div_cancel₀ _ (mul_pos zero_lt_two Q.momentumWidth_pos).ne']
  have hs : Coherent.lengthScale Q.hbar Q.mass Q.omega ≠ 0 := (Coherent.width_pos Q).ne'
  have hm := Q.mass_pos.ne'
  have hw := Q.omega_pos.ne'
  rw [← hα, Q.evolve_coherent, Coherent.displaced_orbit]
  have hx : Coherent.center Q α t = Q.rotateX t a p := by
    rw [Coherent.center, Coherent.meanX_cos_sin]
    simp only [α, Coherent.positionWidth_eq, Coherent.momentumWidth_eq,
      Coherent.width, Coherent.momentumScale, rotateX]
    field_simp
  have hp : Coherent.meanP (Coherent.momentumScale Q.hbar Q.mass Q.omega) Q.omega α t =
      Q.rotateP t a p := by
    rw [Coherent.meanP_cos_sin]
    simp only [α, Coherent.positionWidth_eq, Coherent.momentumWidth_eq,
      Coherent.width, Coherent.momentumScale, rotateP]
    field_simp
  rw [hx, hp]

/-- Weyl covariance for every L² state, with the exact symmetrically
ordered phase. -/
theorem evolve_displacement (t a p : ℝ) (ψ : Hilbert) :
    Q.evolution t (Q.displacement a p ψ) =
      Q.displacement (Q.rotateX t a p) (Q.rotateP t a p) (Q.evolution t ψ) := by
  have hd : Dense (↑(Submodule.span ℂ (Set.range fun q => Q.boost q Q.ground)) : Set Hilbert) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, Q.boosted_ground_complete]
    rfl
  let D := fun x k => (Q.displacement x k).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (Q.evolution t).comp (D a p) =
      (D (Q.rotateX t a p) (Q.rotateP t a p)).comp (Q.evolution t) := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨q, rfl⟩
    change Q.evolution t (Q.displacement a p (Q.boost q Q.ground)) =
      Q.displacement (Q.rotateX t a p) (Q.rotateP t a p) (Q.evolution t (Q.boost q Q.ground))
    rw [← Q.displacement_zero_position, Q.displacement_mul, _root_.map_smul,
      Q.evolve_displaced_ground, Q.evolve_displaced_ground, _root_.map_smul,
      Q.displacement_mul, Q.rotateX_add, Q.rotateP_add, Q.rotate_area, smul_comm]
  exact DFunLike.congr_fun he ψ

theorem undo_evolution (t : ℝ) (ψ : Hilbert) :
    Q.evolution (-t) (Q.evolution t ψ) = ψ := by
  change (Q.evolution (-t) * Q.evolution t) ψ = ψ
  rw [evolution, evolution, ← Spectral.evolve_add, neg_add_cancel, Spectral.evolve_zero,
    one_apply_eq_self]

/-- A phase-space displacement after evolution is observed as the
backward-rotated displacement in the initial state. -/
theorem displacement_evolve (t a p : ℝ) (ψ : Hilbert) :
    Q.displacement a p (Q.evolution t ψ) =
      Q.evolution t (Q.displacement (Q.rotateX (-t) a p) (Q.rotateP (-t) a p) ψ) := by
  have he := Q.evolve_displacement (-t) a p (Q.evolution t ψ)
  rw [Q.undo_evolution] at he
  rw [← he]
  simpa only [neg_neg] using (Q.undo_evolution (-t) (Q.displacement a p (Q.evolution t ψ))).symm

theorem rotated_characteristic (t a p : ℝ) (ψ : Hilbert) :
    ⟪Q.evolution t ψ, Q.displacement a p (Q.evolution t ψ)⟫ =
      ⟪ψ, Q.displacement (Q.rotateX (-t) a p) (Q.rotateP (-t) a p) ψ⟫ := by
  rw [Q.displacement_evolve, Q.evolution_inner]

end Oscillator

namespace FreeParticle

variable (P : FreeParticle)

theorem position_characteristic (ψ : Hilbert) (k : ℝ) :
    charFun (born ψ) k = ⟪ψ, P.boost (P.hbar * k) ψ⟫ := by
  rw [← position_measure, Symmetry.spectral_characteristic _ _ P.actionScale,
    P.position_evolve, neg_mul, neg_neg]

theorem momentum_characteristic (ψ : Hilbert) (k : ℝ) :
    charFun (P.measureMomentum ψ) k = ⟪ψ, translation (-P.hbar * k) ψ⟫ := by
  rw [← P.momentum_measure, Symmetry.spectral_characteristic _ _ P.actionScale,
    P.momentum_evolve]

theorem measureMomentum_finite (ψ : Hilbert) : IsFiniteMeasure (P.measureMomentum ψ) := by
  rw [← P.momentum_measure]
  infer_instance

end FreeParticle

namespace Oscillator

variable (Q : Oscillator)

/-- The oscillator position distribution is determined by a rotated
line through the initial Weyl characteristic function. -/
theorem evolution_position_characteristic (t : ℝ) (ψ : Hilbert) (k : ℝ) :
    charFun (born (Q.evolution t ψ)) k =
      ⟪ψ, Q.displacement (-Q.hbar * k / (Q.mass * Q.omega) * Real.sin (Q.omega * t))
        (Q.hbar * k * Real.cos (Q.omega * t)) ψ⟫ := by
  rw [Q.position_characteristic, ← Q.displacement_zero_position, Q.rotated_characteristic]
  simp only [rotateX, rotateP, mul_neg, Real.cos_neg, Real.sin_neg, zero_mul, mul_zero,
    neg_zero, zero_add, sub_zero, neg_mul, neg_div]

theorem evolution_momentum_characteristic (t : ℝ) (ψ : Hilbert) (k : ℝ) :
    charFun (Q.measureMomentum (Q.evolution t ψ)) k =
      ⟪ψ, Q.displacement (-Q.hbar * k * Real.cos (Q.omega * t))
        (-(Q.mass * Q.omega) * (Q.hbar * k) * Real.sin (Q.omega * t)) ψ⟫ := by
  rw [Q.momentum_characteristic, ← Q.displacement_zero_momentum, Q.rotated_characteristic]
  simp only [rotateX, rotateP, mul_neg, Real.cos_neg, Real.sin_neg, zero_mul, zero_div,
    neg_zero, add_zero, zero_sub, neg_mul, neg_neg]

theorem angle_quarter : Q.omega * (Q.period / 4) = Real.pi / 2 := by
  have hw := Q.omega_pos.ne'
  unfold period
  field_simp
  norm_num

/-- At a quarter period, any position detector samples the initial
momentum divided by mω. The cyclic-to-angular frequency factor 2π is
already included in `measureMomentum`. -/
theorem quarter_position (ψ : Hilbert) :
    born (Q.evolution (Q.period / 4) ψ) =
      (Q.measureMomentum ψ).map (fun p => p / (Q.mass * Q.omega)) := by
  let _ := born_finite (Q.evolution (Q.period / 4) ψ)
  let _ := Q.measureMomentum_finite ψ
  apply Measure.ext_of_charFun
  funext k
  rw [Q.evolution_position_characteristic, Q.angle_quarter, Real.sin_pi_div_two,
    Real.cos_pi_div_two, mul_one, mul_zero, Q.displacement_zero_momentum]
  rw [show (fun p : ℝ => p / (Q.mass * Q.omega)) = ((Q.mass * Q.omega)⁻¹ * ·) by
    funext p; rw [div_eq_inv_mul]]
  rw [charFun_map_mul, Q.momentum_characteristic,
    show -Q.hbar * k / (Q.mass * Q.omega) = -Q.hbar * ((Q.mass * Q.omega)⁻¹ * k) by ring]

/-- Conversely the momentum law becomes the initial position scaled by −mω. -/
theorem quarter_momentum (ψ : Hilbert) :
    Q.measureMomentum (Q.evolution (Q.period / 4) ψ) =
      (born ψ).map (fun x => -(Q.mass * Q.omega) * x) := by
  let _ := Q.measureMomentum_finite (Q.evolution (Q.period / 4) ψ)
  let _ := born_finite ψ
  apply Measure.ext_of_charFun
  funext k
  rw [Q.evolution_momentum_characteristic, Q.angle_quarter, Real.sin_pi_div_two,
    Real.cos_pi_div_two, mul_one, mul_zero, Q.displacement_zero_position,
    charFun_map_mul, Q.position_characteristic,
    show -(Q.mass * Q.omega) * (Q.hbar * k) = Q.hbar * (-(Q.mass * Q.omega) * k) by ring]

end Oscillator

end QM.Wave
