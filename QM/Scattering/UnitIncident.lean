module

public import QM.Scattering.Transmission
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring

/-!
# Unit incident amplitude in the common spatial coordinate

Undo the outgoing normalization and the interface-dependent phase origins.
The squared norms of the resulting amplitudes are the measured flux ratios.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering

open Set MeasureTheory QuantumMechanics QuantumMechanics.RectangularBarrier

namespace Problem

variable (P : Problem)

def incomingAtOrigin : ℂ := P.incident * ray P.k P.Q.lower 0

theorem norm_incomingAtOrigin : ‖P.incomingAtOrigin‖ = ‖P.incident‖ := by
  simp [incomingAtOrigin]

theorem incomingAtOrigin_ne : P.incomingAtOrigin ≠ 0 := by
  rw [← norm_ne_zero_iff, P.norm_incomingAtOrigin]
  exact norm_ne_zero_iff.mpr P.incident_ne_zero

def unitWave (x : ℝ) : ℂ := P.incomingAtOrigin⁻¹ * P.wave x

def reflectedAmplitude : ℂ :=
  P.incomingAtOrigin⁻¹ * (P.reflected * ray (-P.k) P.Q.lower 0)

def transmittedAmplitude : ℂ :=
  P.incomingAtOrigin⁻¹ * ray P.k P.Q.upper 0

theorem unitWave_left :
    EqOn P.unitWave (fun x => planeWave P.k x + P.reflectedAmplitude * planeWave (-P.k) x)
      (Iio P.Q.lower) := by
  intro x hx
  rw [unitWave, P.exterior_left hx]
  change P.incomingAtOrigin⁻¹ *
    (P.incomingAtOrigin * planeWave P.k x +
      (P.reflected * ray (-P.k) P.Q.lower 0) * planeWave (-P.k) x) = _
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ P.incomingAtOrigin_ne, one_mul,
    ← mul_assoc, reflectedAmplitude]

theorem unitWave_right :
    EqOn P.unitWave (fun x => P.transmittedAmplitude * planeWave P.k x)
      (Ioi P.Q.upper) := by
  intro x hx
  rw [unitWave, P.exterior_right hx, ← mul_assoc, transmittedAmplitude]

theorem unitWave_stationary (hh : P.hbar = (Constants.ℏ : ℝ)) :
    P.Q.IsStationaryWave P.E P.unitWave := by
  have hw := P.stationary hh
  refine ⟨contDiff_const.mul hw.contDiff, ?_⟩
  have hd : deriv P.unitWave = fun x => P.incomingAtOrigin⁻¹ * deriv P.wave x := by
    funext x
    exact (((contDiff_one_iff_deriv.mp hw.contDiff).1 x).hasDerivAt.const_mul
      P.incomingAtOrigin⁻¹).deriv
  intro x hl hu
  rw [hd]
  refine ((hw.equation x hl hu).const_mul P.incomingAtOrigin⁻¹).congr_deriv ?_
  rw [unitWave, mul_smul_comm]

theorem unitWave_not_square_integrable : ¬ MemLp P.unitWave 2 volume := by
  intro h
  apply P.wave_not_square_integrable
  simpa [unitWave, ← mul_assoc, P.incomingAtOrigin_ne] using h.const_mul P.incomingAtOrigin

theorem reflectedAmplitude_sq : ‖P.reflectedAmplitude‖ ^ 2 = P.reflection := by
  simp [reflectedAmplitude, reflection, norm_inv, norm_incomingAtOrigin]
  ring

theorem transmittedAmplitude_sq : ‖P.transmittedAmplitude‖ ^ 2 = P.transmission := by
  simp [transmittedAmplitude, transmission, norm_inv, norm_incomingAtOrigin]

theorem unit_flux : ‖P.reflectedAmplitude‖ ^ 2 + ‖P.transmittedAmplitude‖ ^ 2 = 1 := by
  rw [P.reflectedAmplitude_sq, P.transmittedAmplitude_sq, P.reflection_add_transmission]

end Problem

/-- Any positive-energy particle below a finite rectangular barrier admits a
classical stationary scattering wave with unit incoming amplitude, a nonzero
transmitted component, exact flux conservation and the stated transmission law. -/
theorem subbarrier_solution (Q : RectangularBarrier) (E : ℝ) (hE : 0 < E) (hV : E < Q.V₀) :
    let k := Real.sqrt (2 * Q.m * E) / (Constants.ℏ : ℝ)
    let κ := Real.sqrt (2 * Q.m * (Q.V₀ - E)) / (Constants.ℏ : ℝ)
    ∃ (ψ : ℝ → ℂ) (r t : ℂ),
      Q.IsStationaryWave E ψ ∧ ¬ MemLp ψ 2 volume ∧
      EqOn ψ (fun x => planeWave k x + r * planeWave (-k) x) (Iio Q.lower) ∧
      EqOn ψ (fun x => t * planeWave k x) (Ioi Q.upper) ∧
      ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1 ∧ 0 < ‖t‖ ^ 2 ∧ ‖t‖ ^ 2 < 1 ∧
      ‖t‖ ^ 2 = (1 + Q.V₀ ^ 2 * Real.sinh (κ * (Q.upper - Q.lower)) ^ 2 /
        (4 * E * (Q.V₀ - E)))⁻¹ := by
  let P : Problem := ⟨Q, E, Constants.ℏ, hE, Constants.ℏ_pos⟩
  refine ⟨P.unitWave, P.reflectedAmplitude, P.transmittedAmplitude,
    P.unitWave_stationary rfl, P.unitWave_not_square_integrable, P.unitWave_left,
    P.unitWave_right, P.unit_flux, ?_, ?_, ?_⟩
  · rw [P.transmittedAmplitude_sq]
    exact P.transmission_pos
  · rw [P.transmittedAmplitude_sq]
    exact P.transmission_lt_one_below hV
  · rw [P.transmittedAmplitude_sq]
    exact P.transmission_below hV

end QM.Scattering
end
