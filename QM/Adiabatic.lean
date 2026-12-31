module

public import QM.Adiabatic.Interference
public import QM.Adiabatic.Inversion
public import QM.Adiabatic.Measurement
public import QM.Adiabatic.Spectrum

/-!
# Adiabatic evolution of a spin in a rotating magnetic field

For the smooth path H(s) = ħω Rₓ(θs) Z Rₓ(θs)† / 2 the estimates below
hold at every scaled time s. The gap is ħω. The exact transition law,
sharpness, Kato transport, Berry holonomy, and counterdiabatic drive
are proved in the imported modules.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin
open scoped InnerProductSpace

/-- A quantitative two-level case of the gapped adiabatic theorem.
The projection error is in operator norm. The upper-level probability
is the expectation of the complement of the instantaneous ground projection. -/
theorem rotating_spin (h : Hbar) {ω : ℝ} (hw : 0 < ω) (θ : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (v : Space) (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    spectrum ℂ (hamiltonian h ω θ s) = {-(energy h ω : ℂ), (energy h ω : ℂ)} ∧
    scaled ω θ τ s ∈ unitary Op ∧
    (Complex.I * (h.val : ℂ)) • deriv (fun u => scaled ω θ τ u v) s =
      τ • hamiltonian h ω θ s (scaled ω θ τ s v) ∧
    ‖scaled ω θ τ s * ground θ 0 * star (scaled ω θ τ s) - ground θ s‖ ≤
      |θ| / ω * (1 / τ) ∧
    (⟪scaled ω θ τ s v, (1 - ground θ s : Op) (scaled ω θ τ s v)⟫_ℂ).re ≤
      (θ / ω) ^ 2 * (1 / τ ^ 2) := by
  rw [transition_expectation, Complex.ofReal_re]
  exact ⟨instantaneous_spectrum h hw θ s, scaled_unitary hw θ τ s,
    scaled_schrodinger h hw θ hτ s v, runtime_projection_bound hw θ hτ s,
    runtime_excitation_bound hw θ hτ s v hv hn⟩

end QM.Adiabatic
end
