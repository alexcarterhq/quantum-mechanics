module

public import QM.Rutherford.Scattering
public import QM.WaveOperators.StationaryPhase

/-!
# The stationary Fourier multiplier as a boundary value of integrals
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory QuantumMechanics SpaceDHilbertSpace Constants WaveOperators WaveOperators.Dollard
open PhyslibAlpha.Hydrogen Filter
open scoped Topology
local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3

variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l) {x : H}

/-- In the stationary logarithmic convention no energy-dependent phase
remains. These identities hold almost everywhere for a fixed packet. -/
theorem stationary_angular (hx : x ∈ PartialWave.space A P) :
    F (stationaryS A x - x) =ᵐ[volume] fun ξ =>
      let ρ := waveNumber ξ
      let η := sommerfeld A ρ
      (2 * Complex.I * ρ) * action ρ η (angular l) * F x ξ := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (F (stationaryS A x)) (F x),
    PartialWave.stationaryS_fourier A P hx,ae_nonzero] with ξ hs h hξ
  have he : 2 * Complex.I * (waveNumber ξ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (waveNumber_pos hξ).ne')
  dsimp only
  rw [hs,Pi.sub_apply,h,action_angular,mul_div_cancel₀ _ he,sub_mul,one_mul]

/-- Shift the singular power into its integrable half-plane. Its angular
moments have the physical scattering multiplier as their boundary limit. -/
theorem stationary_boundary (hx : x ∈ PartialWave.space A P) :
    ∀ᵐ ξ ∂volume,
      let ρ := waveNumber ξ
      let η := sommerfeld A ρ
      Tendsto (fun ε : ℝ =>
        let s := (ε : ℂ) - Complex.I * η
        (partialS η 0 * (s * (∫ u : ℝ in 0..1, (u : ℂ)^(s-1) * angular l u)) - 1) /
          (2 * Complex.I * ρ) * F x ξ)
        (𝓝[>] 0) (𝓝 (F (stationaryS A x - x) ξ / (2 * Complex.I * ρ))) := by
  filter_upwards [stationary_angular A P hx,ae_nonzero] with ξ he hξ
  have hn : 2 * Complex.I * (waveNumber ξ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (waveNumber_pos hξ).ne')
  dsimp only at he ⊢
  rw [he,mul_assoc (2 * Complex.I * (waveNumber ξ : ℂ)),mul_div_cancel_left₀ _ hn]
  exact (action_boundary _ _ l).mul_const _

end QM.Rutherford
