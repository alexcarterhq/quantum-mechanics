module

public import QM.Rutherford.Detector
public import QM.WaveOperators.Sommerfeld

/-!
# Translating between logarithmic reference conventions
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory QuantumMechanics Constants WaveOperators WaveOperators.Dollard
open scoped Real

/-- A common phase c on all partial waves factors out of the nonforward
amplitude. Only the forward subtraction needs an additive correction. -/
def scaledAction (ρ η : ℝ) (c : ℂ) (p : ℂ → ℂ) : ℂ :=
  c * action ρ η p + (c - 1) * p 0 / (2 * Complex.I * ρ)

theorem scaled_angular (ρ η : ℝ) (c : ℂ) (l : ℕ) :
    scaledAction ρ η c (angular l) =
      (c * partialS η l - 1) / (2 * Complex.I * ρ) := by
  rw [scaledAction,action_angular,angular_forward]
  ring

theorem scaled_off_forward (ρ η : ℝ) (c : ℂ) {p : ℂ → ℂ} (hp : p 0 = 0) :
    scaledAction ρ η c p = ∫ u : ℝ in 0..1, c * amplitude ρ η u * p u := by
  rw [scaledAction,off_forward _ _ hp,hp,mul_zero,zero_div,add_zero]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem differential_invariant (ρ η u : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖c * amplitude ρ η u‖^2 = differential ρ η u := by
  rw [norm_mul,hc,one_mul,differential]

/-- Conversion factor for the comparison law using log |t|. -/
def offsetPhase (η E : ℝ) : ℂ :=
  Complex.exp (((-2 * η * Real.log (4 * E / ℏ.val) : ℝ) : ℂ) * Complex.I)

@[simp] theorem offsetPhase_norm (η E : ℝ) : ‖offsetPhase η E‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

variable (A : HydrogenAtom 3)
local notation "P" => particle A

theorem partial_phase_angular (ξ : Space 3) (l : ℕ) :
    let ρ := waveNumber ξ
    let η := sommerfeld A ρ
    scaledAction ρ η (offsetPhase η ((P).energy ξ)) (angular l) =
      (partialPhase A l ((P).energy ξ) - 1) / (2 * Complex.I * ρ) := by
  simp only [scaled_angular,partialPhase,numberOfEnergy_eq,offsetPhase]

/-- For nonzero incoming frequency and a strictly positive deflection, the
sign of the coupling and the logarithmic reference have no effect on the
differential cross section predicted by the stationary partial phases. -/
theorem atomic_differential {ξ : Space 3} (hξ : ξ ≠ 0) {θ : ℝ} (ht : 0 < θ)
    (hp : θ ≤ π) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖c * amplitude (waveNumber ξ) (sommerfeld A (waveNumber ξ)) (shiftAngle θ)‖^2 =
      (A.k / (4 * (P).energy ξ))^2 / Real.sin (θ/2)^4 := by
  rw [differential_invariant _ _ _ hc,energy_waveNumber,sommerfeld]
  exact rutherford_energy A.k (kineticCoeff_pos A) (waveNumber_pos hξ) ht hp

end QM.Rutherford
