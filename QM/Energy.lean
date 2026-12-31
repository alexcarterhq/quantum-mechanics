module

public import QM.Stone
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Stone
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.SpectralIntegral.SpecTheorem
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The energy random variable and stationary states

On the Hamiltonian domain the Born law has a finite second moment. The
mean-square error of a proposed value is exactly the squared norm of the
residual in the eigenvalue equation. Consequently a normalized vector
has a sharp energy if and only if it is a genuine eigenvector, including
the domain requirement. Its time evolution is just a phase.
-/

@[expose] public section
noncomputable section

namespace QM.Spectral

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem residual_norm_aux (μ : WOTSpectralMeasure ℝ H)
    (T : H →ₗ.[ℂ] H) (heq : WOTSpectralMeasure.maximalSpectralIntegral μ = T)
    (x : T.domain) (E : ℝ) :
    (∫ r, (r - E) ^ 2 ∂μ.diagonalMeasure (x : H)) = ‖T x - (E : ℂ) • (x : H)‖ ^ 2 := by
  subst T
  let c := Complex.I * (E : ℂ)
  have hi := WOTSpectralMeasure.boundedIntegral_sub_maximal_norm_sq μ
    (g := fun _ => c) measurable_const ⟨‖c‖, fun _ => le_rfl⟩ (x : H) x.property
  rw [WOTSpectralMeasure.boundedIntegral_const, ContinuousLinearMapWOT.smul_apply,
    ContinuousLinearMapWOT.one_apply] at hi
  have hnorm (y : H) : ‖c • (x : H) - Complex.I • y‖ = ‖y - (E : ℂ) • (x : H)‖ := by
    rw [show c = Complex.I * (E : ℂ) from rfl, mul_smul, ← smul_sub, norm_smul,
      Complex.norm_I, one_mul, norm_sub_rev]
  have hscalar (r : ℝ) : ‖c - Complex.I * (r : ℂ)‖ ^ 2 = (r - E) ^ 2 := by
    rw [show c = Complex.I * (E : ℂ) from rfl, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_sq_comm]
  simp_rw [hnorm, hscalar] at hi
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => sq_nonneg (t - E))
    (by fun_prop), ← hi, ENNReal.toReal_ofReal (sq_nonneg _)]

variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- The spectral residual formula also holds on branches of arbitrary weight. -/
theorem residual_diagonal (x : T.domain) (E : ℝ) :
    (∫ r, (r - E) ^ 2 ∂(resolution T sa).diagonalMeasure (x : H)) =
      ‖T x - (E : ℂ) • (x : H)‖ ^ 2 :=
  residual_norm_aux (resolution T sa) T (unboundedSpectralTheorem T sa).maximal_eq x E

/-- A single identity gives the second moment at zero and the variance at the mean. -/
theorem residual_norm (x : T.domain) (hx : ‖(x : H)‖ = 1) (E : ℝ) :
    (∫ r, (r - E) ^ 2 ∂(energyLaw T sa x hx : Measure ℝ)) =
      ‖T x - (E : ℂ) • (x : H)‖ ^ 2 :=
  residual_diagonal T sa x E

theorem second_moment (x : T.domain) (hx : ‖(x : H)‖ = 1) :
    (∫ r, r ^ 2 ∂(energyLaw T sa x hx : Measure ℝ)) = ‖T x‖ ^ 2 := by
  simpa using residual_norm T sa x hx 0

theorem square_integrable (x : T.domain) (hx : ‖(x : H)‖ = 1) :
    MemLp (fun r : ℝ => r) 2 (energyLaw T sa x hx : Measure ℝ) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    ((domain_iff_second_moment T sa x).mp x.property)

/-- Recover the operator expectation from the first moment of the real Born law. -/
theorem first_moment (x : T.domain) (hx : ‖(x : H)‖ = 1) :
    (∫ r, r ∂(energyLaw T sa x hx : Measure ℝ)) = (⟪(x : H), T x⟫_ℂ).re := by
  let ν : Measure ℝ := energyLaw T sa x hx
  have h2 : Integrable (fun r : ℝ => r ^ 2) ν := (square_integrable T sa x hx).integrable_sq
  have h1 : Integrable (fun r : ℝ => r) ν := (square_integrable T sa x hx).integrable (by norm_num)
  have hi : (∫ r, (r - 1) ^ 2 ∂ν) = (∫ r, r ^ 2 ∂ν) - 2 * (∫ r, r ∂ν) + 1 := by
    have hprob : IsProbabilityMeasure ν := inferInstanceAs
      (IsProbabilityMeasure (energyLaw T sa x hx : Measure ℝ))
    simp_rw [show ∀ r : ℝ, (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 by intro r; ring]
    have hsub : Integrable (fun r : ℝ => r ^ 2 - 2 * r) ν := h2.sub (h1.const_mul 2)
    rw [integral_add hsub (integrable_const (1 : ℝ)),
      integral_sub h2 (h1.const_mul 2), integral_const_mul]
    simp
  unfold ν at hi
  rw [second_moment T sa x hx, residual_norm T sa x hx, Complex.ofReal_one, one_smul,
    norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hx] at hi
  change (1 : ℝ) ^ 2 - 2 * (⟪(x : H), T x⟫_ℂ).re + ‖T x‖ ^ 2 = _ at hi
  linarith

theorem variance (x : T.domain) (hx : ‖(x : H)‖ = 1) :
    (∫ r, (r - ∫ u, u ∂(energyLaw T sa x hx : Measure ℝ)) ^ 2
      ∂(energyLaw T sa x hx : Measure ℝ)) =
        ‖T x - ((⟪(x : H), T x⟫_ℂ).re : ℂ) • (x : H)‖ ^ 2 := by
  rw [first_moment, residual_norm]

/-- The point-mass law also forces membership in the Hamiltonian domain. -/
theorem law_dirac_iff (x : H) (hx : ‖x‖ = 1) (E : ℝ) :
    (energyLaw T sa x hx : Measure ℝ) = Measure.dirac E ↔
      ∃ h : x ∈ T.domain, T ⟨x, h⟩ = (E : ℂ) • x := by
  constructor
  · intro h
    have hdom : x ∈ T.domain := by
      apply (domain_iff_second_moment T sa x).mpr
      change Integrable _ (energyLaw T sa x hx : Measure ℝ)
      rw [h]
      exact integrable_dirac eNorm_lt_top
    refine ⟨hdom, ?_⟩
    have hsq := residual_norm T sa ⟨x, hdom⟩ hx E
    simp only [h, integral_dirac, sub_self, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))
  · rintro ⟨h, he⟩
    let ν : Measure ℝ := energyLaw T sa x hx
    have hprob : IsProbabilityMeasure ν := inferInstanceAs
      (IsProbabilityMeasure (energyLaw T sa x hx : Measure ℝ))
    have hsq : (∫ r, (r - E) ^ 2 ∂ν) = 0 := by
      simpa only [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        residual_norm T sa ⟨x, h⟩ hx E
    have hi : Integrable (fun r => (r - E) ^ 2) ν :=
      ((square_integrable T sa ⟨x, h⟩ hx).sub (memLp_const E)).integrable_sq
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => sq_nonneg (t - E)) hi).mp hsq
    have hae : (id : ℝ → ℝ) =ᵐ[ν] fun _ => E := by
      filter_upwards [hz] with r hr
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
    calc
      ν = Measure.map id ν := Measure.map_id.symm
      _ = Measure.map (fun _ => E) ν := Measure.map_congr hae
      _ = Measure.dirac E := by rw [Measure.map_const, measure_univ, one_smul]

/-- The physical phase of a stationary state at energy E. -/
def phase (h : Hbar) (E t : ℝ) : ℂ :=
  Complex.exp ((-Complex.I / (h.val : ℂ) * (E : ℂ)) * (t : ℂ))

@[simp] theorem phase_zero (h : Hbar) (E : ℝ) : phase h E 0 = 1 := by simp [phase]

theorem phase_norm (h : Hbar) (E t : ℝ) : ‖phase h E t‖ = 1 := by
  simp [phase, Complex.norm_exp, div_eq_mul_inv, Complex.mul_re]

theorem phase_derivative (h : Hbar) (E t : ℝ) :
    HasDerivAt (phase h E) (phase h E t * (-Complex.I / (h.val : ℂ) * (E : ℂ))) t := by
  have ht : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  unfold phase
  simpa only [mul_one] using (ht.const_mul (-Complex.I / (h.val : ℂ) * (E : ℂ))).cexp

/-- The propagator acts diagonally on each eigenspace, even with degeneracy. -/
theorem evolve_eigenvector (h : Hbar) (x : T.domain) (E : ℝ)
    (he : T x = (E : ℂ) • (x : H)) (t : ℝ) :
    evolve T sa h t (x : H) = phase h E t • (x : H) := by
  let ψ := fun r => phase h E r • (x : H)
  have hψ : IsSolution h T ψ := by
    refine ⟨fun r => T.domain.smul_mem _ x.property, fun r => ?_⟩
    change HasDerivAt ψ ((-Complex.I / (h.val : ℂ)) • T (phase h E r • x)) r
    rw [LinearPMap.map_smul, he, smul_smul, smul_smul]
    convert (phase_derivative h E r).smul_const (x : H) using 1
    congr 1
    ring
  have hφ : IsSolution h T (fun r => evolve T sa h r (x : H)) :=
    ⟨preserves_domain T sa h x, derivative T sa h x⟩
  exact congrFun (solution_unique h T (LinearPMap.IsSelfAdjoint.isSymmetric sa) hφ hψ
    (by simp [ψ])) t

end QM.Spectral
