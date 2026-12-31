module

public import QM.WaveOperators.Detection
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-!
# Quadratic phases and signed changes of scale

The quadratic phase group multiplies by `exp(iπa‖q‖²)`. Its parameter
is purely geometric. The signed pullback `u(q) ↦ u(aq)` is bounded
for every nonzero real scale, including a negative time of flight.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform InnerProductSpace SchwartzMap ContDiff

namespace QM.WaveOperators

variable {n : ℕ}

/-- The Plancherel unitary agrees with the Fourier integral a.e. on `L¹ ∩ L²`. -/
theorem forward_ae {f : Space n → ℂ} (hf : Integrable f)
    (u : SpaceDHilbertSpace n) (hu : u =ᵐ[volume] f) :
    fourierUnitary n u =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner hf
  have hp (g : 𝓢(Space n, ℂ)) :
      Lp.toTemperedDistribution (fourierUnitary n u) g = ∫ x, g x • 𝓕 f x := by
    rw [fourierUnitary_apply, ← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    calc
      _ = ∫ x, 𝓕 g x • f x := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      _ = _ := by
        have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space n))
          (μ := volume) (ν := volume) continuous_fourierChar continuous_inner g.integrable hf
        rw [flip_innerₗ] at h
        simpa only [SchwartzMap.fourier_coe] using! h
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using hp (hs'.toSchwartzMap hg')

def phaseSymbol (x : Space n) : ℝ := -π * ‖x‖ ^ 2

theorem symbol_measurable (n : ℕ) :
    AEStronglyMeasurable (phaseSymbol (n := n)) volume := by
  apply Continuous.aestronglyMeasurable
  unfold phaseSymbol
  fun_prop

/-- Strongly continuous unitary group of quadratic phases. -/
def chirp (n : ℕ) : Dynamics (SpaceDHilbertSpace n) :=
  Dynamics.ofHamiltonian ⟨1, one_pos⟩ (multiplier phaseSymbol)
    (multiplier_selfAdjoint (symbol_measurable n))

def chirpFactor (a : ℝ) (q : Space n) : ℂ :=
  Complex.exp ((π : ℂ) * Complex.I * (a : ℂ) * (‖q‖ : ℂ) ^ 2)

theorem chirp_ae (a : ℝ) (u : SpaceDHilbertSpace n) :
    (chirp n).U a u =ᵐ[volume] fun q => chirpFactor a q * u q := by
  refine (multiplier_evolve ⟨1, one_pos⟩ (symbol_measurable n) a u).trans ?_
  refine Eventually.of_forall fun q => ?_
  simp only [phase, phaseSymbol, chirpFactor, div_one]
  push_cast
  congr 2
  ring

theorem chirpFactor_norm (a : ℝ) (q : Space n) : ‖chirpFactor a q‖ = 1 := by
  simp [chirpFactor, Complex.norm_exp, ← Complex.ofReal_pow]

variable {a : ℝ}

theorem pull_mem (ha : a ≠ 0) (u : SpaceDHilbertSpace n) :
    MemLp (fun q : Space n => u (a • q)) 2 volume := by
  have hm : Measurable (fun q : Space n => a • q) := by fun_prop
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable u).comp_measurable hm).aestronglyMeasurable).mpr
      (Integrable.comp_smul (Lp.memLp u).norm.integrable_sq ha)

def pullLinear (ha : a ≠ 0) :
    SpaceDHilbertSpace n →ₗ[ℂ] SpaceDHilbertSpace n where
  toFun u := (pull_mem ha u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(pull_mem ha (u + v)).coeFn_toLp,
      Lp.coeFn_add ((pull_mem ha u).toLp _) ((pull_mem ha v).toLp _),
      (pull_mem ha u).coeFn_toLp, (pull_mem ha v).coeFn_toLp,
      (Measure.quasiMeasurePreserving_smul volume ha).ae_eq_comp (Lp.coeFn_add u v)]
      with q h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₅.trans ((congrArg₂ (· + ·) h₃ h₄).symm.trans h₂.symm))
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(pull_mem ha (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((pull_mem ha u).toLp _), (pull_mem ha u).coeFn_toLp,
      (Measure.quasiMeasurePreserving_smul volume ha).ae_eq_comp (Lp.coeFn_smul c u)]
      with q h₁ h₂ h₃ h₄
    exact h₁.trans (h₄.trans ((congrArg (c • ·) h₃).symm.trans h₂.symm))

theorem pull_sq (ha : a ≠ 0) (u : SpaceDHilbertSpace n) :
    ‖pullLinear ha u‖ ^ 2 = |(a ^ n)⁻¹| * ‖u‖ ^ 2 := by
  rw [Coulomb.l2_norm, Coulomb.l2_norm]
  have he := Measure.integral_comp_smul volume (fun q : Space n => ‖u q‖ ^ 2) a
  rw [Space.finrank_eq_dim, smul_eq_mul] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [(pull_mem ha u).coeFn_toLp] with q hq
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hq

/-- Signed change of scale with no Jacobian prefactor. -/
def pull (ha : a ≠ 0) : SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  (pullLinear ha).mkContinuous (Real.sqrt |(a ^ n)⁻¹|) fun u => by
    have h := congrArg Real.sqrt (pull_sq ha u)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (abs_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h.le

theorem pull_ae (ha : a ≠ 0) (u : SpaceDHilbertSpace n) :
    pull ha u =ᵐ[volume] fun q => u (a • q) :=
  (pull_mem ha u).coeFn_toLp

theorem pull_norm_sq (ha : a ≠ 0) (u : SpaceDHilbertSpace n) :
    ‖pull ha u‖ ^ 2 = |(a ^ n)⁻¹| * ‖u‖ ^ 2 := pull_sq ha u

end QM.WaveOperators
