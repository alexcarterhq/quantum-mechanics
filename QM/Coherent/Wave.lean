module

public import QM.Coherent.EnergyBasis
public import QM.Coherent.Position
public import QM.Wave.Oscillator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A normalized Gaussian solution in L² of the line

The oscillator modes form an orthonormal basis. Their coherent series has
both an L² limit and a pointwise sum. An almost-everywhere convergent
subsequence of finite partial sums identifies the two.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Complex (I)

variable (Q : QM.Wave.Oscillator)

/-- The unique state obtained by transporting the sequence solution to the Hermite basis. -/
def wave (α : ℂ) (t : ℝ) : QM.Wave.Hilbert := orbitInBasis Q.system.modes Q.omega α t

@[simp] theorem wave_zero (α : ℂ) : wave Q α 0 = inBasis Q.system.modes α := by
  rw [wave, orbitInBasis, orbit_zero, inBasis]

@[simp] theorem norm_wave (α : ℂ) (t : ℝ) : ‖wave Q α t‖ = 1 :=
  norm_orbitInBasis Q.system _ _ _

theorem wave_poisson (α : ℂ) (t : ℝ) (n : ℕ) :
    Q.system.probability (wave Q α t) n = poisson α n := mode_probability Q.system _ _ _ _

theorem wave_mem_domain (α : ℂ) (t : ℝ) : wave Q α t ∈ Q.hamiltonian.op.domain :=
  mem_closed_domain Q.system (hbar := Q.hbar) (ω := Q.omega) rfl α t

theorem wave_differentiable (α : ℂ) : Differentiable ℝ (wave Q α) :=
  fun t => (orbitInBasis_hasDerivAt Q.system.modes Q.omega α t).differentiableAt

theorem wave_equation (α : ℂ) (t : ℝ) :
    (I * Q.hbar) • deriv (wave Q α) t =
      Q.hamiltonian.op ⟨wave Q α t, wave_mem_domain Q α t⟩ :=
  closed_schrodinger Q.system (hbar := Q.hbar) (ω := Q.omega) rfl α t

theorem wave_unique (α : ℂ) (ψ : ℝ → QM.Wave.Hilbert)
    (h₀ : ψ 0 = wave Q α 0) (hd : Differentiable ℝ ψ)
    (hm : ∀ t, ψ t ∈ Q.hamiltonian.op.domain)
    (he : ∀ t, (I * Q.hbar) • deriv ψ t = Q.hamiltonian.op ⟨ψ t, hm t⟩) :
    ψ = wave Q α := by
  rw [wave_zero] at h₀
  funext t
  exact closed_solution_unique Q.system (hbar := Q.hbar) (ω := Q.omega) rfl
    Q.hbar_pos.ne' α ψ h₀ hd hm he t

theorem wave_energy (α : ℂ) (t : ℝ) :
    ⟪wave Q α t, Q.hamiltonian.op ⟨wave Q α t, wave_mem_domain Q α t⟩⟫_ℂ =
      (meanEnergy Q.hbar Q.omega α : ℂ) :=
  closed_energy_expectation Q.system (hbar := Q.hbar) (ω := Q.omega) rfl α t

theorem gaussian_ae (α : ℂ) : ⇑(inBasis Q.system.modes α) =ᵐ[volume] gaussian Q.reference α :=
  inBasis_gaussian_ae Q.system.modes Q.reference Q.mode_ae α

theorem wave_ae (α : ℂ) (t : ℝ) :
    ⇑(wave Q α t) =ᵐ[volume] fun x =>
      phase (Q.omega / 2) t * gaussian Q.reference (phase Q.omega t * α) x := by
  rw [wave, orbitInBasis_eq]
  filter_upwards [Lp.coeFn_smul (phase (Q.omega / 2) t)
    (inBasis Q.system.modes (phase Q.omega t * α)),
    gaussian_ae Q (phase Q.omega t * α)] with x h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]

theorem length_relation :
    Real.sqrt 2 * Q.reference.ξ = 2 * lengthScale Q.hbar Q.mass Q.omega := by
  have hx := Q.reference.ξ_pos
  have hm := Q.mass_pos
  have hw := Q.omega_pos
  have hh := Q.hbar_pos
  unfold lengthScale
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Q.length_sq, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

def center (α : ℂ) (t : ℝ) : ℝ :=
  meanX (lengthScale Q.hbar Q.mass Q.omega) Q.omega α t

def density (α : ℂ) (t x : ℝ) : ℝ :=
  (Real.sqrt Real.pi * Q.reference.ξ)⁻¹ *
    Real.exp (-((x - center Q α t) / Q.reference.ξ) ^ 2)

theorem wave_density (α : ℂ) (t : ℝ) :
    (fun x => ‖wave Q α t x‖ ^ 2) =ᵐ[volume] density Q α t := by
  filter_upwards [wave_ae Q α t] with x hx
  rw [hx, norm_mul, norm_phase, one_mul, gaussian_density, density, center, meanX_eq,
    ← length_relation, sub_div]
  rw [show Real.sqrt 2 * Q.reference.ξ * (phase Q.omega t * α).re / Q.reference.ξ =
      Real.sqrt 2 * (phase Q.omega t * α).re by
    have h := Q.reference.ξ_ne_zero
    field_simp]

theorem wave_probability (α : ℂ) (t : ℝ) : IsProbabilityMeasure (QM.Wave.born (wave Q α t)) :=
  QM.Wave.born_probability (norm_wave Q α t)

theorem position_probability (α : ℂ) (t : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (QM.Wave.born (wave Q α t)).real s = ∫ x in s, density Q α t x := by
  rw [QM.Wave.born_real (Lp.memLp _) hs]
  exact integral_congr_ae (ae_restrict_of_ae (wave_density Q α t))

theorem density_integral (α : ℂ) (t : ℝ) : ∫ x, density Q α t x = 1 := by
  have h := position_probability Q α t MeasurableSet.univ
  rw [QM.Wave.born_mass, norm_wave, one_pow, setIntegral_univ] at h
  exact h.symm

end QM.Coherent
end
