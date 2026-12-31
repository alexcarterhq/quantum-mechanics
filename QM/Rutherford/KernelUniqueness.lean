module

public import QM.Rutherford.AngularUniqueness
public import QM.Rutherford.Scattering
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The physical partial-wave phases uniquely determine the nonforward kernel
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory QuantumMechanics Constants WaveOperators WaveOperators.Dollard
open scoped Real
local notation "μ" => (volume.restrict (Set.Ioc (0 : ℝ) 1))
variable (A : HydrogenAtom 3) (ξ : Space 3)

/-- Subtracting just the first-order Legendre mode already tests the
necessary integrability at the forward direction. -/
theorem weighted_integrable (g : ℝ → ℂ) :
    Integrable (weighted g) μ ↔ Integrable (subtest g 1) μ := by
  refine ⟨fun h => subtest_integrable h 1,fun h => ?_⟩
  have he : weighted g = fun u => (coefficient 1 1)⁻¹ * subtest g 1 u := by
    funext u
    rw [subtest_expansion,Finset.sum_range_one,pow_zero,one_mul,zero_add,
      inv_mul_cancel_left₀ (coefficient_diag 1)]
  rw [he]
  exact h.const_mul _

theorem kernel_weighted : Integrable (weighted (kernel A ξ)) μ :=
  (weighted_integrable _).mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mp (kernel_integrable_sub A ξ 1))

theorem kernel_continuous : ContinuousOn (kernel A ξ) (Set.Ioc 0 1) := by
  unfold kernel amplitude
  exact continuousOn_const.mul (continuousOn_const.mul
    (Complex.continuous_ofReal.continuousOn.cpow_const fun _ hu =>
      Complex.ofReal_mem_slitPlane.mpr hu.1))

/-- A kernel and a complex forward term represent the same physical
multiplier when these equalities hold for every partial wave. -/
def Represents (g : ℝ → ℂ) (a : ℂ) : Prop :=
  ∀ l : ℕ, a + (∫ u : ℝ in 0..1, g u * (angular l u - 1)) =
    (partialPhase A l ((particle A).energy ξ) - 1) / (2 * Complex.I * waveNumber ξ)

theorem kernel_represents :
    Represents A ξ (kernel A ξ) (angularMoment A ξ 0) := fun l =>
  (moment_split A ξ l).symm.trans (moment_eq A ξ l)

theorem kernel_unique {g : ℝ → ℂ} {a : ℂ}
    (hi : Integrable (weighted g) μ) (he : Represents A ξ g a) :
    a = angularMoment A ξ 0 ∧ g =ᵐ[μ] kernel A ξ := by
  refine subtracted_unique hi (kernel_weighted A ξ) fun l => ?_
  have ht := (he l).trans (kernel_represents A ξ l).symm
  simp only [intervalIntegral.integral_of_le zero_le_one] at ht
  exact ht

/-- Every continuous representative of this class has Rutherford's squared
modulus at each strictly positive physical deflection. -/
theorem unique_differential (hξ : ξ ≠ 0) {g : ℝ → ℂ} {a : ℂ}
    (hi : Integrable (weighted g) μ) (he : Represents A ξ g a)
    (hc : ContinuousOn g (Set.Ioc 0 1)) {θ : ℝ} (ht : 0 < θ) (hp : θ ≤ π) :
    ‖g (shiftAngle θ)‖^2 =
      (A.k / (4 * (particle A).energy ξ))^2 / Real.sin (θ/2)^4 := by
  have eq := Measure.eqOn_Ioc_of_ae_eq volume (kernel_unique A ξ hi he).2 hc (kernel_continuous A ξ)
  have hu : shiftAngle θ ∈ Set.Ioc 0 1 := by
    refine ⟨shiftAngle_pos ht hp,?_⟩
    rw [shiftAngle_eq]
    linarith [Real.neg_one_le_cos θ]
  rw [eq hu]
  exact kernel_differential A hξ ht hp

end QM.Rutherford
