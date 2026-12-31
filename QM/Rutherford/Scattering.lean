module

public import QM.Rutherford.Convention
public import QM.WaveOperators.DollardPhaseShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The angular kernel of the time-dependent Coulomb scattering operator
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory QuantumMechanics SpaceDHilbertSpace Constants WaveOperators WaveOperators.Dollard
open PhyslibAlpha.Hydrogen
open scoped Real
local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3

variable (A : HydrogenAtom 3)

/-- The ordinary function for positive deflection in the log |t| comparison. -/
def kernel (ξ : Space 3) (u : ℝ) : ℂ :=
  let ρ := waveNumber ξ
  let η := sommerfeld A ρ
  offsetPhase η ((particle A).energy ξ) * amplitude ρ η u

/-- Distributional moment of the amplitude, with the forward term retained. -/
def angularMoment (ξ : Space 3) (l : ℕ) : ℂ :=
  let ρ := waveNumber ξ
  let η := sommerfeld A ρ
  scaledAction ρ η (offsetPhase η ((particle A).energy ξ)) (angular l)

theorem moment_eq (ξ : Space 3) (l : ℕ) :
    angularMoment A ξ l =
      (partialPhase A l ((particle A).energy ξ) - 1) /
        (2 * Complex.I * waveNumber ξ) :=
  partial_phase_angular A ξ l

theorem kernel_integrable_sub (ξ : Space 3) (l : ℕ) :
    IntervalIntegrable (fun u : ℝ => kernel A ξ u * (angular l u - 1)) volume 0 1 := by
  simpa only [kernel,angular_forward,mul_assoc] using!
    (amplitude_integrable (waveNumber ξ) (sommerfeld A (waveNumber ξ)) l).const_mul
      (offsetPhase (sommerfeld A (waveNumber ξ)) ((particle A).energy ξ))

theorem moment_split (ξ : Space 3) (l : ℕ) :
    angularMoment A ξ l = angularMoment A ξ 0 +
      ∫ u : ℝ in 0..1, kernel A ξ u * (angular l u - 1) := by
  unfold angularMoment kernel
  dsimp only
  rw [scaled_angular _ _ _ 0,scaledAction,action_split,angular_forward]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem kernel_differential {ξ : Space 3} (hξ : ξ ≠ 0) {θ : ℝ} (ht : 0 < θ)
    (hp : θ ≤ π) :
    ‖kernel A ξ (shiftAngle θ)‖^2 =
      (A.k / (4 * (particle A).energy ξ))^2 / Real.sin (θ/2)^4 :=
  atomic_differential A hξ ht hp (offsetPhase_norm _ _)

variable {l : ℕ} (P : harmonicSubmodule 3 l) {x : H}

/-- For every packet in a fixed harmonic subspace the exact time-dependent
operator S−I has the regularized moment as its Fourier multiplier, with
the outgoing-wave normalization factor 2iρ. -/
theorem scattering_angular (hx : x ∈ PartialWave.space A P) :
    F (S A x - x) =ᵐ[volume] fun ξ =>
      (2 * Complex.I * waveNumber ξ) * angularMoment A ξ l * F x ξ := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (F (S A x)) (F x),PartialWave.S_fourier A P hx,ae_nonzero]
    with ξ hs h hξ
  have he : 2 * Complex.I * (waveNumber ξ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (waveNumber_pos hξ).ne')
  rw [hs,Pi.sub_apply,h,moment_eq,mul_div_cancel₀ _ he,sub_mul,one_mul]

/-- The same kernel which tests S−I against every angular mode yields the
Rutherford cross section away from the forward ray. -/
theorem scattering_rutherford (hx : x ∈ PartialWave.space A P) :
    ∀ᵐ ξ ∂volume,
      F (S A x - x) ξ =
        (2 * Complex.I * waveNumber ξ) *
          (angularMoment A ξ 0 +
            ∫ u : ℝ in 0..1, kernel A ξ u * (angular l u - 1)) * F x ξ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ π →
        ‖kernel A ξ (shiftAngle θ)‖^2 =
          (A.k / (4 * (particle A).energy ξ))^2 / Real.sin (θ/2)^4 := by
  filter_upwards [scattering_angular A P hx,ae_nonzero] with ξ he hξ
  exact ⟨by rw [he,moment_split],fun _ ht hp => kernel_differential A hξ ht hp⟩

/-- Integrating the nonforward kernel in the time-comparison convention
over all azimuths. The integral uses the solid-angle Jacobian. -/
theorem kernel_acceptance {ξ : Space 3} (hξ : ξ ≠ 0)
    {α β : ℝ} (ha : 0 < α) (hab : α ≤ β) (hb : β ≤ π) :
    (∫ θ in α..β, 2 * π * Real.sin θ * ‖kernel A ξ (shiftAngle θ)‖ ^ 2) =
      π * (sommerfeld A (waveNumber ξ))^2 / (waveNumber ξ)^2 *
        ((shiftAngle α)⁻¹ - (shiftAngle β)⁻¹) := by
  rw [← annulus_eq (waveNumber_pos hξ) (sommerfeld A (waveNumber ξ)) ha hab hb,annulus]
  simp only [kernel,differential_invariant _ _ _ (offsetPhase_norm _ _)]

end QM.Rutherford
