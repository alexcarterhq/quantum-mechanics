/-
Free Schrödinger dynamics in position space.
-/
module

public import QM.Wave.Flow
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Position-space free evolution

The L² Fourier transform identifies an initial position wavefunction with its
frequency amplitude. Conjugating the frequency group by that unitary defines
the free propagator and transports the validated momentum predictions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace QM.Wave

/-- Mathlib's Plancherel isometry, specialized to the line. -/
def fourier : Hilbert ≃ₗᵢ[ℂ] Hilbert := Lp.fourierTransformₗᵢ ℝ ℂ

/-- The initial position wavefunction whose Fourier amplitude is flat on `[0,K]`. -/
def packet (K : ℝ) : Hilbert := fourier.symm (bandVector K)

@[simp] theorem fourier_packet (K : ℝ) : fourier (packet K) = bandVector K :=
  fourier.apply_symm_apply _

@[simp] theorem norm_packet {K : ℝ} (hK : 0 < K) : ‖packet K‖ = 1 := by
  rw [packet, fourier.symm.norm_map, norm_bandVector hK]

namespace FreeParticle

variable (P : FreeParticle)

/-- The position-space propagator `𝓕⁻¹ exp(-i t E / ℏ) 𝓕`. -/
def propagator (t : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert :=
  fourier.trans ((P.frequencyFlow t).trans fourier.symm)

theorem propagator_apply (t : ℝ) (ψ : Hilbert) :
    P.propagator t ψ = fourier.symm (P.frequencyFlow t (fourier ψ)) := rfl

@[simp] theorem fourier_propagator (t : ℝ) (ψ : Hilbert) :
    fourier (P.propagator t ψ) = P.frequencyFlow t (fourier ψ) :=
  fourier.apply_symm_apply _

@[simp] theorem propagator_zero (ψ : Hilbert) : P.propagator 0 ψ = ψ := by
  apply fourier.injective
  rw [fourier_propagator, frequencyFlow_zero]

theorem propagator_add (t u : ℝ) (ψ : Hilbert) :
    P.propagator (t + u) ψ = P.propagator t (P.propagator u ψ) := by
  apply fourier.injective
  simp only [fourier_propagator, frequencyFlow_add]

/-- Unitary time evolution preserves the position-space Born mass. -/
theorem propagator_probability (t : ℝ) {ψ : Hilbert} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (born (P.propagator t ψ)) :=
  born_probability (((P.propagator t).norm_map ψ).trans hψ)

/-- Strong continuity of the position-space unitary group. -/
theorem propagator_continuous (ψ : Hilbert) : Continuous fun t => P.propagator t ψ :=
  fourier.symm.continuous.comp (P.frequencyFlow_continuous (fourier ψ))

/-- Frequency-wise velocity gives the position-space derivative under the inverse
Fourier transform, provided it is square integrable. -/
theorem propagator_hasDerivAt (ψ : Hilbert)
    (hψ : MemLp (P.velocity (fourier ψ)) 2 volume) (t : ℝ) :
    HasDerivAt (fun u => P.propagator u ψ)
      (fourier.symm (P.frequencyFlow t (hψ.toLp (P.velocity (fourier ψ))))) t := by
  let F := fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact F.hasFDerivAt.comp_hasDerivAt t (P.frequencyFlow_hasDerivAt _ hψ t)

/-- The prepared finite-band state lies in the generator domain. -/
theorem packet_velocity_memLp (K : ℝ) :
    MemLp (P.velocity (fourier (packet K))) 2 volume := by
  rw [fourier_packet]
  exact (bandVector_mul_memLp K (Complex.continuous_ofReal.comp P.energy_continuous)).const_mul
    (-Complex.I / (P.hbar : ℂ))

theorem packet_differentiable (K : ℝ) :
    Differentiable ℝ fun t => P.propagator t (packet K) :=
  fun t => (P.propagator_hasDerivAt _ (P.packet_velocity_memLp K) t).differentiableAt

/-- Momentum measurement for a state given in position space. -/
def measureMomentum (ψ : Hilbert) : Measure ℝ := P.momentumLaw (fourier ψ)

theorem measureMomentum_probability {ψ : Hilbert} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (P.measureMomentum ψ) :=
  P.momentumLaw_probability (born_probability ((fourier.norm_map ψ).trans hψ))

/-- Conservation of the full momentum measure, with no differentiability assumption. -/
theorem measureMomentum_propagator (t : ℝ) (ψ : Hilbert) :
    P.measureMomentum (P.propagator t ψ) = P.measureMomentum ψ := by
  simp only [measureMomentum, fourier_propagator]
  exact (P.momentumLaw_congr (P.frequencyFlow_ae t (fourier ψ))).trans
    (P.momentumLaw_evolve t (fourier ψ))

theorem measureMomentum_packet (t K : ℝ) :
    P.measureMomentum (P.propagator t (packet K)) = P.momentumLaw (P.evolve t (band K)) := by
  rw [measureMomentum_propagator, momentumLaw_evolve, measureMomentum, fourier_packet]
  exact P.momentumLaw_congr (bandVector_ae K)

/-- For a normalized position-space packet the momentum in a subinterval is
uniform, at every time. -/
theorem packet_interval {K a b : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ K)
    (t : ℝ) :
    (P.measureMomentum (P.propagator t (packet K))).real (Icc (P.momentum a) (P.momentum b)) =
      (b - a) / K := by
  rw [measureMomentum_packet]
  exact P.band_interval hK ha hab hb t

/-- A freely evolving normalized position-space packet puts exactly half its
mass in the momentum window `[0, π ℏ K]`. -/
theorem packet_lower_half {K : ℝ} (hK : 0 < K) (t : ℝ) :
    (P.measureMomentum (P.propagator t (packet K))).real (Icc 0 (Real.pi * P.hbar * K)) =
      1 / 2 := by
  rw [measureMomentum_packet]
  exact P.band_lower_half hK t

end FreeParticle
end QM.Wave

end
