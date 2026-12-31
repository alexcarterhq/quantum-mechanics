module

public import QM.WaveOperators.RadialMatch
public import QM.WaveOperators.PhaseRatio
import Mathlib.Tactic.Ring

/-!
# Exact Coulomb phase shifts of the time-dependent scattering matrix

For the physical Dollard wave operators using `log(t)`, the scattering
matrix in angular channel `ℓ` multiplies by
`exp(−2iη log(4E/ℏ)) Γ(ℓ+1+iη)/Γ(ℓ+1−iη)`. The result applies to
every radial profile in the channel and every real charge product.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l) (d : Direction)

namespace Laplace

/-- Removing a band by countable exhaustion needs only cancellation of
the known free residue. No division by a packet amplitude is involved. -/
theorem amplitude_jump :
    ∀ᵐ ξ ∂volume, amplitude A P (distorted A d) ξ * jump A d l (waveNumber ξ) =
      amplitude A P (plain A) ξ := by
  filter_upwards [ae_nonzero,ae_all_iff.mpr (fun n => ae_all_iff.mpr
    fun m => match_band A P d (Band.cover n m))] with ξ hξ he
  have hρ := waveNumber_pos hξ
  obtain ⟨n,m,hw⟩ := Band.covers hρ
  have h := he n m
  let W := Band.cover n m
  change amplitude A P (distorted A d) ξ * (sample A W (waveNumber ξ) *
    residue A d A.k l (waveNumber ξ)) = amplitude A P (plain A) ξ *
      (sample A W (waveNumber ξ) * residue A d 0 l (waveNumber ξ)) at h
  rw [residue_jump A d l hρ] at h
  apply mul_right_cancel₀ (mul_ne_zero (sample_ne A W hw) (residue_ne A d 0 l hρ))
  exact Eq.trans (by ring) h

theorem distorted_relation :
    (distorted A .outgoing).map (PartialWave.weighted A P 0) =ᵐ[volume] fun ξ =>
      partialPhase A l ((particle A).energy ξ) *
        (distorted A .incoming).map (PartialWave.weighted A P 0) ξ := by
  filter_upwards [ae_nonzero,amplitude_jump A P .incoming,amplitude_jump A P .outgoing]
    with ξ hξ hi ho
  have h := ho.trans hi.symm
  rw [jump_relation A l hξ,← mul_assoc] at h
  have he := mul_right_cancel₀ (jump_ne A .outgoing l (waveNumber ξ)) h
  have hc : (κ A : ℂ) ∈ right := κ_pos A
  apply mul_left_cancel₀ (factor_ne A A.k l hc (waveNumber ξ))
  refine he.trans ?_
  rw [amplitude,show (distorted A .incoming).k = A.k from rfl,mul_assoc,mul_comm _ (partialPhase _ _ _)]

end Laplace

namespace PartialWave

local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

/-- The S-matrix on a full harmonic channel, as a bounded function of
the self-adjoint kinetic Hamiltonian. -/
theorem S_eq {x : H} (hx : x ∈ space A P) :
    S A x = (partialMultiplier A l).operator K hK x :=
  phase_criterion A P (partialMultiplier A l) (Laplace.distorted_relation A P) hx

/-- The exact phase multiplier in the Fourier representation. -/
theorem S_fourier {x : H} (hx : x ∈ space A P) :
    F (S A x) =ᵐ[volume] fun ξ => partialPhase A l ((particle A).energy ξ) * F x ξ := by
  rw [S_eq A P hx]
  exact (particle A).fourier_multiplier_ae (partialMultiplier A l) x

theorem S_fourier_explicit {x : H} (hx : x ∈ space A P) :
    F (S A x) =ᵐ[volume] fun ξ =>
      let η := sommerfeld A (waveNumber ξ)
      let E := (particle A).energy ξ
      Complex.exp (((-2 * η * Real.log (4 * E / ℏ.val) : ℝ) : ℂ) * Complex.I) *
        Rutherford.partialS η l * F x ξ := by
  refine (S_fourier A P hx).trans (Eventually.of_forall fun ξ => ?_)
  simp only [partialPhase,numberOfEnergy_eq]

end PartialWave

end QM.WaveOperators.Dollard
