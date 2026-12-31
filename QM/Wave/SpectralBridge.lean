module

public import QM.Symmetry
public import QM.Wave.MomentUncertainty

/-!
# Concrete spectral measures, functional calculus and wave dynamics

For a continuous real multiplier the spectrum's probability law is the
pushforward of the density |ψ|² dx. We prove this by solving the evolution
problem explicitly and identifying characteristic functions, then recover
the whole bounded Borel functional calculus by polarization. Conjugating
by the Fourier isometry gives the corresponding momentum and free energy
statements on position-space L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal

namespace QM.Wave

section Multipliers

variable {m : ℝ → ℂ} (hm : Measurable m) (hb : ∃ C : ℝ, ∀ x, ‖m x‖ ≤ C)

include hm hb in
theorem multiplier_memLp (ψ : Hilbert) :
    MemLp (fun x => m x * ψ x) 2 volume := by
  refine ((Lp.memLp ψ).norm.const_mul hb.choose).mono'
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb.choose_spec x) (norm_nonneg _)

def multiplyState (ψ : Hilbert) : Hilbert :=
  (multiplier_memLp hm hb ψ).toLp _

theorem multiplyState_ae (ψ : Hilbert) :
    multiplyState hm hb ψ =ᵐ[volume] fun x => m x * ψ x :=
  (multiplier_memLp hm hb ψ).coeFn_toLp

def multiplyLinear : Hilbert →ₗ[ℂ] Hilbert where
  toFun := multiplyState hm hb
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [multiplyState_ae hm hb (ψ + φ), Lp.coeFn_add ψ φ,
      Lp.coeFn_add (multiplyState hm hb ψ) (multiplyState hm hb φ),
      multiplyState_ae hm hb ψ, multiplyState_ae hm hb φ] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₃, h₂, Pi.add_apply, h₄, h₅, mul_add]
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [multiplyState_ae hm hb (c • ψ), Lp.coeFn_smul c ψ,
      Lp.coeFn_smul c (multiplyState hm hb ψ), multiplyState_ae hm hb ψ] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- Multiplication by a bounded measurable complex function on the line. -/
def multiplier : Hilbert →L[ℂ] Hilbert :=
  (multiplyLinear hm hb).mkContinuous hb.choose fun ψ => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [multiplyState_ae hm hb ψ] with x hx
    change ‖multiplyState hm hb ψ x‖ ≤ _
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb.choose_spec x) (norm_nonneg _)

theorem multiplier_ae (ψ : Hilbert) :
    multiplier hm hb ψ =ᵐ[volume] fun x => m x * ψ x :=
  multiplyState_ae hm hb ψ

theorem multiplier_expectation (ψ : Hilbert) :
    ⟪ψ, multiplier hm hb ψ⟫ = ∫ x, m x ∂born ψ := by
  have hm' : AEMeasurable (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable ψ).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [L2.inner_def, born, integral_withDensity_eq_integral_toReal_smul₀ hm'
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [multiplier_ae hm hb ψ] with x hx
  rw [RCLike.inner_apply, hx, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]

end Multipliers

namespace FreeParticle

variable (P : FreeParticle) {g : ℝ → ℝ} (hg : Continuous g)

/-- The physical scale parameter used by the abstract quantum dynamics. -/
abbrev actionScale : Hbar := ⟨P.hbar, P.hbar_pos⟩

def phaseMultiplier (t : ℝ) : Hilbert →L[ℂ] Hilbert :=
  multiplier (m := fun x => P.centralPhase (-t * g x))
    (P.centralPhase_continuous.comp (continuous_const.mul hg)).measurable
    ⟨1, fun _ => (P.norm_centralPhase _).le⟩

theorem phaseMultiplier_ae (t : ℝ) (ψ : Hilbert) :
    P.phaseMultiplier hg t ψ =ᵐ[volume] fun x => P.centralPhase (-t * g x) * ψ x :=
  multiplier_ae _ _ _

private theorem phaseMultiplier_mem {ψ : Hilbert} (hψ : ψ ∈ (diagonal g).domain) (t : ℝ) :
    P.phaseMultiplier hg t ψ ∈ (diagonal g).domain := by
  apply mem_diagonal_iff.mpr
  refine (Lp.memLp (P.phaseMultiplier hg t (diagonal g ⟨ψ, hψ⟩))).ae_eq ?_
  filter_upwards [P.phaseMultiplier_ae hg t (diagonal g ⟨ψ, hψ⟩),
    P.phaseMultiplier_ae hg t ψ, diagonal_apply_ae ψ hψ] with x h₁ h₂ h₃
  simp only [h₁, h₂, h₃, mul_left_comm]

private theorem phaseMultiplier_solution (ψ : (diagonal g).domain) :
    Spectral.IsSolution P.actionScale (diagonal g)
      (fun t => P.phaseMultiplier hg t (ψ : Hilbert)) := by
  let F := fun t => P.phaseMultiplier hg t (ψ : Hilbert)
  have hmem := P.phaseMultiplier_mem hg ψ.property
  refine ⟨hmem, fun t => ?_⟩
  let χ := diagonal g ⟨F t, hmem t⟩
  have he : -χ =ᵐ[volume] fun x => ((-g x : ℝ) : ℂ) * F t x := by
    filter_upwards [Lp.coeFn_neg χ, diagonal_apply_ae (F t) (hmem t)] with x h₁ h₂
    simp only [h₁, Pi.neg_apply, χ, h₂, Complex.ofReal_neg, neg_mul]
  have hf (u : ℝ) : F (u + t) =ᵐ[volume] fun x => P.centralPhase (u * -g x) * F t x := by
    filter_upwards [P.phaseMultiplier_ae hg (u + t) (ψ : Hilbert),
      P.phaseMultiplier_ae hg t (ψ : Hilbert)] with x h₁ h₂
    simp only [F, h₁, h₂, show -(u + t) * g x = u * -g x + -t * g x by ring,
      centralPhase_add, mul_assoc]
  have hd : HasDerivAt (fun u => F (u + t)) ((Complex.I / P.hbar) • -χ) (t - t) := by
    rw [sub_self]
    exact P.phase_hasDerivAt_zero (f := fun x => -g x) he hf
  have h := hd.scomp (h := fun u => u - t) t ((hasDerivAt_id' t).sub_const t)
  change HasDerivAt F ((-Complex.I / P.hbar) • χ) t
  simpa only [Function.comp_def, sub_add_cancel, one_smul, neg_div, neg_smul, smul_neg] using h

/-- The abstract dynamics of a continuous multiplication observable acts by
phase multiplication, even on states outside its generator domain. -/
theorem diagonal_evolve (t : ℝ) :
    Spectral.evolve (diagonal g) (diagonal_selfAdjoint hg) P.actionScale t =
      P.phaseMultiplier hg t := by
  let D := diagonal g
  have hs := diagonal_selfAdjoint hg
  let V := Spectral.evolve D hs P.actionScale
  have he (ψ : D.domain) : (fun r => V r (ψ : Hilbert)) =
      (fun r => P.phaseMultiplier hg r (ψ : Hilbert)) := by
    refine Spectral.solution_unique P.actionScale D
      (LinearPMap.IsSelfAdjoint.isSymmetric hs)
      ⟨Spectral.preserves_domain D hs P.actionScale ψ, Spectral.derivative D hs P.actionScale ψ⟩
      (P.phaseMultiplier_solution hg ψ) ?_
    simp only [V, Spectral.evolve_zero, one_apply_eq_self]
    symm
    apply Lp.ext
    simpa only [neg_zero, zero_mul, centralPhase_zero, one_mul] using
      P.phaseMultiplier_ae hg 0 (ψ : Hilbert)
  apply ContinuousLinearMap.ext
  intro ψ
  let A := {v : Hilbert | V t v = P.phaseMultiplier hg t v}
  have hc : IsClosed A := isClosed_eq (V t).continuous (P.phaseMultiplier hg t).continuous
  have hi : (D.domain : Set Hilbert) ⊆ A := fun v hv => congrFun (he ⟨v, hv⟩) t
  exact closure_minimal hi hc (hs.dense_domain ψ)

theorem diagonal_evolve_ae (t : ℝ) (ψ : Hilbert) :
    Spectral.evolve (diagonal g) (diagonal_selfAdjoint hg) P.actionScale t ψ =ᵐ[volume]
      fun x => P.centralPhase (-t * g x) * ψ x := by
  rw [P.diagonal_evolve hg]
  exact P.phaseMultiplier_ae hg t ψ

end FreeParticle

theorem born_finite (ψ : Hilbert) : IsFiniteMeasure (born ψ) :=
  isFiniteMeasure_withDensity_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)).2

section SpectralLaw

variable {g : ℝ → ℝ} (hg : Continuous g)

/-- The complete spectral measure of a multiplier equals the pushforward of
its Born law, including for vectors outside the operator domain. -/
theorem diagonal_measure (ψ : Hilbert) :
    (Spectral.resolution (diagonal g) (diagonal_selfAdjoint hg)).diagonalMeasure ψ =
      (born ψ).map g := by
  let _ := born_finite ψ
  apply Measure.ext_of_charFun
  funext t
  -- The characteristic function is dimensionless. Either choice of positive
  -- physical units gives the same answer, so use unit scale in this proof.
  let P : FreeParticle := ⟨1, 1, one_pos, one_pos⟩
  rw [Symmetry.spectral_characteristic _ _ P.actionScale, P.diagonal_evolve hg,
    FreeParticle.phaseMultiplier, multiplier_expectation, charFun_apply_real]
  have hi : AEStronglyMeasurable (fun y : ℝ => Complex.exp (t * (y : ℂ) * Complex.I))
      ((born ψ).map g) := Continuous.aestronglyMeasurable (by fun_prop)
  rw [integral_map hg.measurable.aemeasurable hi]
  simp only [P, FreeParticle.centralPhase, neg_mul, neg_neg,
    one_mul, div_one, Complex.ofReal_mul]

/-- The abstract bounded Borel functional calculus acts as pointwise
multiplication by the composed symbol. -/
theorem diagonal_functional_calculus {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Symmetry.boundedFunction (diagonal g) (diagonal_selfAdjoint hg) hf hb =
      multiplier (hf.comp hg.measurable) ⟨hb.choose, fun x => hb.choose_spec (g x)⟩ := by
  let A := Symmetry.boundedFunction (diagonal g) (diagonal_selfAdjoint hg) hf hb
  let B := multiplier (hf.comp hg.measurable) ⟨hb.choose, fun x => hb.choose_spec (g x)⟩
  have hq (ψ : Hilbert) : ⟪ψ, A ψ⟫ = ⟪ψ, B ψ⟫ := by
    unfold A B
    rw [Symmetry.boundedFunction_expectation, diagonal_measure hg, multiplier_expectation,
      integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]
    rfl
  have he : A.toLinearMap = B.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro ψ
    change ⟪A ψ, ψ⟫ = ⟪B ψ, ψ⟫
    exact (inner_conj_symm (A ψ) ψ).symm.trans
      ((congrArg (starRingEnd ℂ) (hq ψ)).trans (inner_conj_symm (B ψ) ψ))
  exact ContinuousLinearMap.ext fun ψ => DFunLike.congr_fun he ψ

/-- The spectral projector on a Borel set is the detector window on its preimage. -/
theorem diagonal_event {s : Set ℝ} (hs : MeasurableSet s) :
    Spectral.event (diagonal g) (diagonal_selfAdjoint hg) s =
      window (hs.preimage hg.measurable) := by
  let f := s.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C :=
    ⟨1, fun x => by by_cases hx : x ∈ s <;> simp [f, hx]⟩
  have he := diagonal_functional_calculus hg hf hb
  unfold Symmetry.boundedFunction at he
  rw [WOTSpectralMeasure.boundedIntegral_indicator _ hs] at he
  rw [Spectral.event, he]
  apply ContinuousLinearMap.ext
  intro ψ
  apply Lp.ext
  refine (multiplier_ae _ _ ψ).trans (EventuallyEq.trans ?_ (window_ae _ ψ).symm)
  exact Eventually.of_forall fun x => by
    by_cases hx : g x ∈ s <;> simp [f, hx]

end SpectralLaw

theorem position_measure (ψ : Hilbert) :
    (Spectral.resolution position position_selfAdjoint).diagonalMeasure ψ = born ψ := by
  simpa only [Measure.map_id] using! diagonal_measure continuous_id ψ

theorem position_event {s : Set ℝ} (hs : MeasurableSet s) :
    Spectral.event position position_selfAdjoint s = window hs :=
  diagonal_event continuous_id hs


section FourierMultipliers

open Symmetry.Transform

variable {g : ℝ → ℝ} (hg : Continuous g)

private theorem fourier_intertwines (g : ℝ → ℝ) :
    (ofUnitary fourier.symm).Intertwines (diagonal g) (fourier.symm.unitaryConj (diagonal g)) := by
  intro ψ
  exact (LinearPMap.image_iff (fourier.symm.map_mem_unitaryConj_domain ψ)).mp
    (fourier.symm.unitaryConj_map_apply' ψ).symm

theorem fourier_diagonal_measure (ψ : Hilbert) :
    (Spectral.resolution (fourier.symm.unitaryConj (diagonal g))
      (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm)
      ).diagonalMeasure ψ = (born (fourier ψ)).map g := by
  have h := (ofUnitary fourier.symm).diagonalMeasure (diagonal_selfAdjoint hg)
    (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm)
    (fourier_intertwines g) (fourier ψ)
  change (Spectral.resolution _ _).diagonalMeasure (fourier.symm (fourier ψ)) = _ at h
  rw [fourier.symm_apply_apply, diagonal_measure hg] at h
  exact h

theorem fourier_diagonal_event {s : Set ℝ} (hs : MeasurableSet s) (ψ : Hilbert) :
    Spectral.event (fourier.symm.unitaryConj (diagonal g))
      (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm) s ψ =
      fourier.symm (window (hs.preimage hg.measurable) (fourier ψ)) := by
  have h := (ofUnitary fourier.symm).spectral_event (diagonal_selfAdjoint hg)
    (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm)
    (fourier_intertwines g) hs
  have hx := (ofUnitary fourier.symm).operator_apply
    (Spectral.event (diagonal g) (diagonal_selfAdjoint hg) s) (fourier ψ)
  rw [h, diagonal_event hg hs] at hx
  change Spectral.event _ _ s (fourier.symm (fourier ψ)) =
      fourier.symm (window (hs.preimage hg.measurable) (fourier ψ)) at hx
  rwa [fourier.symm_apply_apply] at hx

theorem fourier_diagonal_functional_calculus {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (ψ : Hilbert) :
    fourier (Symmetry.boundedFunction (fourier.symm.unitaryConj (diagonal g))
      (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm) hf hb ψ)
      =ᵐ[volume] fun k => f (g k) * fourier ψ k := by
  have h := (ofUnitary fourier.symm).functional_calculus (diagonal_selfAdjoint hg)
    (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm)
    (fourier_intertwines g) hf hf hb hb (fun _ => rfl)
  have hx := (ofUnitary fourier.symm).operator_apply
    (Symmetry.boundedFunction (diagonal g) (diagonal_selfAdjoint hg) hf hb) (fourier ψ)
  rw [h, diagonal_functional_calculus hg hf hb] at hx
  change Symmetry.boundedFunction _ _ hf hb (fourier.symm (fourier ψ)) =
      fourier.symm (multiplier (hf.comp hg.measurable)
        ⟨hb.choose, fun x => hb.choose_spec (g x)⟩ (fourier ψ)) at hx
  rw [fourier.symm_apply_apply] at hx
  rw [hx, fourier.apply_symm_apply]
  exact multiplier_ae _ _ _

theorem fourier_diagonal_evolve (h : Hbar) (t : ℝ) (ψ : Hilbert) :
    fourier (Spectral.evolve (fourier.symm.unitaryConj (diagonal g))
      (LinearPMap.unitaryConj_isSelfAdjoint (diagonal_selfAdjoint hg) fourier.symm) h t ψ) =
      Spectral.evolve (diagonal g) (diagonal_selfAdjoint hg) h t (fourier ψ) := by
  have he := unitaryConj_evolve h fourier.symm (diagonal_selfAdjoint hg) (fourier ψ) t
  rw [fourier.symm_apply_apply] at he
  rw [← he, fourier.apply_symm_apply]

end FourierMultipliers

namespace FreeParticle

variable (P : FreeParticle)

/-- Equality with the concrete momentum law, for every initial state. -/
theorem momentum_measure (ψ : Hilbert) :
    (Spectral.resolution P.momentumOperator P.momentumOperator_selfAdjoint).diagonalMeasure ψ =
      P.measureMomentum ψ :=
  fourier_diagonal_measure P.momentum_continuous ψ

/-- Equality of operators, hence of the vectors produced by the detectors. -/
theorem momentum_event {s : Set ℝ} (hs : MeasurableSet s) :
    Spectral.event P.momentumOperator P.momentumOperator_selfAdjoint s =
      P.momentumProjection hs :=
  ContinuousLinearMap.ext (fourier_diagonal_event P.momentum_continuous hs)

theorem hamiltonian_measure (ψ : Hilbert) :
    (Spectral.resolution P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op).diagonalMeasure ψ =
      (born (fourier ψ)).map P.energy :=
  fourier_diagonal_measure P.energy_continuous ψ

theorem hamiltonian_event {s : Set ℝ} (hs : MeasurableSet s) (ψ : Hilbert) :
    Spectral.event P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op s ψ =
      fourier.symm (window (hs.preimage P.energy_continuous.measurable) (fourier ψ)) :=
  fourier_diagonal_event P.energy_continuous hs ψ

/-- The sign is fixed by the convention `exp(-it X/ℏ)`. -/
theorem position_evolve (t : ℝ) (ψ : Hilbert) :
    Spectral.evolve position position_selfAdjoint P.actionScale t ψ = P.boost (-t) ψ := by
  apply Lp.ext
  exact (P.diagonal_evolve_ae continuous_id t ψ).trans (P.boost_ae (-t) ψ).symm

/-- Position translation is exactly the group generated by momentum. -/
theorem momentum_evolve (a : ℝ) (ψ : Hilbert) :
    Spectral.evolve P.momentumOperator P.momentumOperator_selfAdjoint P.actionScale a ψ =
      translation a ψ := by
  apply fourier.injective
  rw [P.fourier_translation]
  refine (fourier_diagonal_evolve P.momentum_continuous P.actionScale a ψ).trans ?_
  apply Lp.ext
  refine (P.diagonal_evolve_ae P.momentum_continuous a (fourier ψ)).trans ?_
  refine EventuallyEq.trans ?_ (P.boost_ae _ _).symm
  refine Eventually.of_forall fun k => ?_
  simp only [show -a * P.momentum k = P.momentum (-a) * k by unfold momentum; ring]

/-- The abstract self-adjoint dynamics agrees with the explicit free propagator. -/
theorem hamiltonian_evolve (t : ℝ) (ψ : Hilbert) :
    Spectral.evolve P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op P.actionScale t ψ =
      P.propagator t ψ := by
  apply fourier.injective
  rw [P.fourier_propagator]
  refine (fourier_diagonal_evolve P.energy_continuous P.actionScale t ψ).trans ?_
  apply Lp.ext
  exact (P.diagonal_evolve_ae P.energy_continuous t (fourier ψ)).trans
    (P.frequencyFlow_ae t (fourier ψ)).symm

theorem position_domain_iff_boost (ψ : Hilbert) (p : ℝ) :
    ψ ∈ position.domain ↔ DifferentiableAt ℝ (fun q => P.boost q ψ) p := by
  rw [Spectral.domain_iff_differentiable position position_selfAdjoint P.actionScale ψ (-p)]
  simp_rw [P.position_evolve]
  constructor
  · intro hd
    simpa only [Function.comp_def, neg_neg] using! hd.comp p (hasDerivAt_id' p).neg.differentiableAt
  · intro hd
    have hd' : DifferentiableAt ℝ (fun q => P.boost q ψ) (- -p) := by
      rwa [neg_neg]
    exact hd'.comp (-p) (hasDerivAt_id' (-p)).neg.differentiableAt

theorem momentum_domain_iff_translation (ψ : Hilbert) (a : ℝ) :
    ψ ∈ P.momentumOperator.domain ↔ DifferentiableAt ℝ (fun u => translation u ψ) a := by
  rw [Spectral.domain_iff_differentiable P.momentumOperator P.momentumOperator_selfAdjoint
    P.actionScale ψ a]
  simp_rw [P.momentum_evolve]
  rfl

theorem hamiltonian_domain_iff_propagator (ψ : Hilbert) (t : ℝ) :
    ψ ∈ P.hamiltonian.op.domain ↔ DifferentiableAt ℝ (fun u => P.propagator u ψ) t := by
  rw [Spectral.domain_iff_differentiable P.hamiltonian.op P.hamiltonian.isSelfAdjoint_op
    P.actionScale ψ t]
  simp_rw [P.hamiltonian_evolve]
  rfl

end FreeParticle
end QM.Wave
