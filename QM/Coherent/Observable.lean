module

public import QM.Coherent.Covariance
public import QM.Coherent.Displacement

/-!
# Position and momentum of a moving coherent state

These statements use the self-adjoint multiplication and Fourier multiplier
operators in L²(ℝ). The means and widths agree with their number-basis values.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open LinearPMap (expectedValue standardDeviation)

variable (Q : QM.Wave.Oscillator)

theorem wave_mem_position (α : ℂ) (t : ℝ) :
    wave Q α t ∈ QM.Wave.position.domain := by
  rw [displaced_orbit]
  exact QM.Wave.position.domain.smul_mem _ (LinearPMap.mem_domain_of_mem_graph
    (position_displacement_graph Q.toFreeParticle _ _ Q.ground_mem_position))

theorem wave_mem_momentum (α : ℂ) (t : ℝ) :
    wave Q α t ∈ Q.toFreeParticle.momentumOperator.domain := by
  rw [displaced_orbit]
  exact Q.toFreeParticle.momentumOperator.domain.smul_mem _ (LinearPMap.mem_domain_of_mem_graph
    (momentum_displacement_graph Q.toFreeParticle _ _ Q.ground_mem_momentum))

theorem wave_position_moments (α : ℂ) (t : ℝ) :
    expectedValue QM.Wave.position ⟨wave Q α t, wave_mem_position Q α t⟩ = center Q α t ∧
    standardDeviation QM.Wave.position ⟨wave Q α t, wave_mem_position Q α t⟩ = width Q := by
  have h := shifted_moments QM.Wave.position
    (Q.toFreeParticle.displacement (center Q α t)
      (meanP (momentumScale Q.hbar Q.mass Q.omega) Q.omega α t))
    Q.ground_mem_position Q.norm_ground Q.ground_position_mean _
    (position_displacement_graph Q.toFreeParticle _ _ Q.ground_mem_position)
    (norm_phase _ _) (displaced_orbit Q α t) (wave_mem_position Q α t)
  rwa [Q.ground_position_sd, positionWidth_eq] at h

theorem wave_momentum_moments (α : ℂ) (t : ℝ) :
    expectedValue Q.toFreeParticle.momentumOperator ⟨wave Q α t, wave_mem_momentum Q α t⟩ =
      meanP (momentumScale Q.hbar Q.mass Q.omega) Q.omega α t ∧
    standardDeviation Q.toFreeParticle.momentumOperator ⟨wave Q α t, wave_mem_momentum Q α t⟩ =
      momentumScale Q.hbar Q.mass Q.omega := by
  have h := shifted_moments Q.toFreeParticle.momentumOperator
    (Q.toFreeParticle.displacement (center Q α t)
      (meanP (momentumScale Q.hbar Q.mass Q.omega) Q.omega α t))
    Q.ground_mem_momentum Q.norm_ground Q.ground_momentum_mean _
    (momentum_displacement_graph Q.toFreeParticle _ _ Q.ground_mem_momentum)
    (norm_phase _ _) (displaced_orbit Q α t) (wave_mem_momentum Q α t)
  rwa [Q.ground_momentum_sd, momentumWidth_eq] at h

theorem wave_uncertainty (α : ℂ) (t : ℝ) :
    standardDeviation QM.Wave.position ⟨wave Q α t, wave_mem_position Q α t⟩ *
      standardDeviation Q.toFreeParticle.momentumOperator
        ⟨wave Q α t, wave_mem_momentum Q α t⟩ = Q.hbar / 2 := by
  rw [(wave_position_moments Q α t).2, (wave_momentum_moments Q α t).2,
    ← positionWidth_eq, ← momentumWidth_eq]
  simpa only [Q.ground_position_sd, Q.ground_momentum_sd] using Q.ground_uncertainty

/-- A direct comparison with every normalized vector on the common operator domain. -/
theorem wave_attains_minimum (α : ℂ) (t : ℝ) (ψ : QM.Wave.Hilbert)
    (hx : ψ ∈ QM.Wave.position.domain) (hp : ψ ∈ Q.toFreeParticle.momentumOperator.domain)
    (hn : ‖ψ‖ = 1) :
    standardDeviation QM.Wave.position ⟨wave Q α t, wave_mem_position Q α t⟩ *
      standardDeviation Q.toFreeParticle.momentumOperator ⟨wave Q α t, wave_mem_momentum Q α t⟩ ≤
    standardDeviation QM.Wave.position ⟨ψ, hx⟩ *
      standardDeviation Q.toFreeParticle.momentumOperator ⟨ψ, hp⟩ := by
  rw [wave_uncertainty]
  exact Q.toFreeParticle.heisenberg_full hx hp hn

end QM.Coherent
end
