module

public import QM.Coherent.Motion
public import QM.Wave.EnergyBasis
import Mathlib.Tactic.Ring

/-!
# Coherent states for the closed oscillator Hamiltonian

For a complete set of modes with oscillator energies the sequence-space
solution gives the unique strong solution for the self-adjoint closure of
the operator on their finite span.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp InnerProductSpace
open Complex (I)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (B : QM.Wave.EnergyBasis ℕ H)

theorem mode_probability (ω : ℝ) (α : ℂ) (t : ℝ) (n : ℕ) :
    B.probability (orbitInBasis B.modes ω α t) n = poisson α n := by
  rw [QM.Wave.EnergyBasis.probability, orbitInBasis_coeff, orbit_poisson]

theorem norm_orbitInBasis (ω : ℝ) (α : ℂ) (t : ℝ) :
    ‖orbitInBasis B.modes ω α t‖ = 1 := by
  rw [orbitInBasis, LinearIsometryEquiv.norm_map, norm_orbit]

variable [CompleteSpace H] {hbar ω : ℝ} (hB : B.level = energy hbar ω)

include hB in
theorem mem_closed_domain (α : ℂ) (t : ℝ) :
    orbitInBasis B.modes ω α t ∈ B.hamiltonian.op.domain := by
  rw [B.mem_domain_iff, hB]
  exact orbitInBasis_energy_domain B.modes hbar ω α t

theorem closed_action (α : ℂ) (t : ℝ) :
    B.hamiltonian.op ⟨orbitInBasis B.modes ω α t, mem_closed_domain B hB α t⟩ =
      B.modes.repr.symm (hamiltonian hbar ω (orbit ω α t) (orbit_mem_energy_domain hbar ω α t)) := by
  apply B.modes.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext n
  rw [B.coefficient, hB]
  change (energy hbar ω n : ℂ) * B.modes.repr (orbitInBasis B.modes ω α t) n =
    (energy hbar ω n : ℂ) * orbit ω α t n
  rw [orbitInBasis_coeff]

/-- Strong Schrödinger equation for the closed, self-adjoint energy operator. -/
theorem closed_schrodinger (α : ℂ) (t : ℝ) :
    (I * hbar) • deriv (orbitInBasis B.modes ω α) t =
      B.hamiltonian.op ⟨orbitInBasis B.modes ω α t, mem_closed_domain B hB α t⟩ := by
  rw [closed_action B hB, orbitInBasis_schrodinger]

theorem closed_energy_expectation (α : ℂ) (t : ℝ) :
    ⟪orbitInBasis B.modes ω α t,
      B.hamiltonian.op ⟨orbitInBasis B.modes ω α t, mem_closed_domain B hB α t⟩⟫_ℂ =
        (meanEnergy hbar ω α : ℂ) := by
  have hs := B.mean_energy ⟨orbitInBasis B.modes ω α t, mem_closed_domain B hB α t⟩
  apply hs.unique
  change HasSum (fun n =>
    ((B.level n * B.probability (orbitInBasis B.modes ω α t) n : ℝ) : ℂ)) _
  rw [Complex.hasSum_ofReal]
  simp_rw [hB, mode_probability]
  simpa only [poisson_weight] using energy_mean hbar ω α

omit [CompleteSpace H] in
include hB in
theorem closed_energy_variance (α : ℂ) (t : ℝ) :
    HasSum (fun n => (B.level n - meanEnergy hbar ω α) ^ 2 *
      B.probability (orbitInBasis B.modes ω α t) n) ((hbar * ω) ^ 2 * intensity α) := by
  simp_rw [hB, mode_probability]
  simpa only [poisson_weight] using energy_variance hbar ω α

include hB in
/-- Strong uniqueness requires a nonzero coefficient of the time derivative. -/
theorem closed_solution_unique (hh : hbar ≠ 0) (α : ℂ) (ψ : ℝ → H)
    (h₀ : ψ 0 = inBasis B.modes α) (hd : Differentiable ℝ ψ)
    (hm : ∀ t, ψ t ∈ B.hamiltonian.op.domain)
    (he : ∀ t, (I * hbar) • deriv ψ t = B.hamiltonian.op ⟨ψ t, hm t⟩)
    (t : ℝ) : ψ t = orbitInBasis B.modes ω α t := by
  apply B.modes.repr.injective
  rw [orbitInBasis, LinearIsometryEquiv.apply_symm_apply]
  apply flow_unique (frequency ω) (state α) (ψ := fun s => B.modes.repr (ψ s))
  · rw [h₀, inBasis, LinearIsometryEquiv.apply_symm_apply]
  · intro s n
    let ev := ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp
      B.modes.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    have hdiff : HasDerivAt (fun u => B.modes.repr (ψ u) n) (B.modes.repr (deriv ψ s) n) s :=
      ev.hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt
    refine hdiff.congr_deriv ?_
    have he' := B.coefficient ⟨ψ s, hm s⟩ n
    rw [← he, map_smul, hB] at he'
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh))
    change I * (hbar : ℂ) * B.modes.repr (deriv ψ s) n =
      (energy hbar ω n : ℂ) * B.modes.repr (ψ s) n at he'
    rw [he', energy, frequency]
    push_cast
    apply Complex.ext <;> simp <;> ring

end QM.Coherent
end
