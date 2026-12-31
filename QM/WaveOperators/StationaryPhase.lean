module

public import QM.WaveOperators.StationaryScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The stationary Gamma ratio from the time-dependent waves

In the `log(4Et/ℏ)` convention the partial scattering operator is the
stationary Γ-ratio, with no additional phase. For `log(2Et/ℏ)` there
is an extra factor `exp(−2iη log 2)`. For arbitrary superpositions the
full velocity distributions agree in all three conventions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (c : ℝ)
local notation "P" => particle A

theorem scaled_phase_shift (hc : 0 < c) (l : ℕ) {ξ : Space 3} (hξ : ξ ≠ 0) :
    phase ℏ (-1) (scaleSymbol A c ξ) * phase ℏ (-1) (scaleSymbol A c ξ) *
      partialPhase A l ((P).energy ξ) =
      Laplace.oscillate (-2 * sommerfeld A (waveNumber ξ) * Real.log (4/c)) *
        Rutherford.partialS (sommerfeld A (waveNumber ξ)) l := by
  have he : 0 < (P).energy ξ := mul_pos (P).scale_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hlog : Real.log (4 * (P).energy ξ / ℏ.val) =
      Real.log (4/c) + Real.log (c * (P).energy ξ / ℏ.val) := by
    rw [← Real.log_mul (by positivity) (div_pos (mul_pos hc he) ℏ.2).ne']
    congr 1
    field_simp
  rw [← energyShift_eq]
  simp only [energyShift,partialPhase,numberOfEnergy_eq,hlog,Laplace.oscillate]
  rw [← mul_assoc,← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast
  ring

namespace PartialWave

variable {l : ℕ} (Q : harmonicSubmodule 3 l)

theorem scaledS_fourier (hc : 0 < c) {x : H} (hx : x ∈ space A Q) :
    F (scaledS A c x) =ᵐ[volume] fun ξ =>
      Laplace.oscillate (-2 * sommerfeld A (waveNumber ξ) * Real.log (4/c)) *
        Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F x ξ := by
  rw [scaledS_apply]
  refine (scaleShift_ae A c (-1) _).trans ?_
  filter_upwards [ae_nonzero,S_fourier A Q (scaleShift_mem A c Q (-1) hx),
    scaleShift_ae A c (-1) x] with ξ hξ hs he
  rw [hs,he,← scaled_phase_shift A c hc l hξ]
  ring

theorem energyS_fourier {x : H} (hx : x ∈ space A Q) :
    F (energyS A x) =ᵐ[volume] fun ξ =>
      Laplace.oscillate (-2 * sommerfeld A (waveNumber ξ) * Real.log 2) *
        Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F x ξ := by
  have h := scaledS_fourier A 2 Q zero_lt_two hx
  rw [show (4 : ℝ)/2 = 2 by norm_num,scaledS_two] at h
  exact h

/-- The time-dependent scattering operator on the whole channel is
exactly the stationary partial-wave Γ-ratio. -/
theorem stationaryS_fourier {x : H} (hx : x ∈ space A Q) :
    F (stationaryS A x) =ᵐ[volume] fun ξ =>
      Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F x ξ := by
  have h := scaledS_fourier A 4 Q (by norm_num) hx
  simpa only [stationaryS,div_self (show (4 : ℝ) ≠ 0 by norm_num),Real.log_one,mul_zero,
    Laplace.oscillate,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using h

theorem scaleShift_commutes (r : ℝ) {x : H} (hx : x ∈ space A Q) :
    S A ((scaleShift A c).U r x) = (scaleShift A c).U r (S A x) := by
  apply (F).injective
  apply Lp.ext
  filter_upwards [S_fourier A Q (scaleShift_mem A c Q r hx),scaleShift_ae A c r x,
    scaleShift_ae A c r (S A x),S_fourier A Q hx] with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂,mul_left_comm]

end PartialWave

theorem S_scaleShift (r : ℝ) (x : H) :
    S A ((scaleShift A c).U r x) = (scaleShift A c).U r (S A x) := by
  let C := (S A).comp ((scaleShift A c).U r) - ((scaleShift A c).U r).comp (S A)
  have ht : C.ker = ⊤ := by
    refine PartialWave.total A _ C.isClosed_ker ?_
    exact fun _ Q n => sub_eq_zero.mpr (PartialWave.scaleShift_commutes A c Q r
      (PartialWave.orbital_mem A Q n))
  have hx : x ∈ C.ker := by rw [ht]; trivial
  exact sub_eq_zero.mp hx

theorem scaledS_phase (x : H) : scaledS A c x = (scaleShift A c).U (-2) (S A x) := by
  rw [scaledS_apply,S_scaleShift,Dynamics.compose]
  norm_num

/-- A global comparison, including arbitrary angular superpositions. -/
theorem scaledS_velocityLaw (x : H) :
    (P).velocityLaw (scaledS A c x) = (P).velocityLaw (S A x) := by
  rw [scaledS_phase,scaleShift_velocityLaw]

theorem stationaryS_unitary : stationaryS A ∈ unitary (H →L[ℂ] H) := scaledS_unitary A 4

theorem stationaryS_flight (x : H) {B : Set (Space 3)} (hB : MeasurableSet B) :
    Tendsto (fun t => (density (Coulomb.propagator A t (stationaryWave A .incoming x))).real
      (flightEvent t B)) atTop (𝓝 (((P).velocityLaw (stationaryS A x)).real B)) := by
  have h := scaledWave_flight A 4 .outgoing (stationaryS A x) hB
  rw [scaledS_reconstruct] at h
  exact h

end QM.WaveOperators.Dollard
