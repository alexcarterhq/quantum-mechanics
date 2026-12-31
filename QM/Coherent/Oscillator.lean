module

public import QM.Coherent.Flow
public import QM.Coherent.Quadrature
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The harmonic oscillator in the number basis

The spectrum includes the zero-point energy. The solution rotates the
coherent label and retains the overall phase from that energy.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp InnerProductSpace
open Complex (I)

/-- Number frequency with the zero-point term. -/
def frequency (ω : ℝ) (n : ℕ) : ℝ := (n + 1 / 2) * ω

/-- Written in the same order as the energy levels of QM.Wave.Oscillator. -/
def energy (hbar ω : ℝ) (n : ℕ) : ℝ := (n + 1 / 2) * hbar * ω

def meanEnergy (hbar ω : ℝ) (α : ℂ) : ℝ := (intensity α + 1 / 2) * hbar * ω

theorem energy_mean (hbar ω : ℝ) (α : ℂ) :
    HasSum (fun n => energy hbar ω n * ‖state α n‖ ^ 2) (meanEnergy hbar ω α) := by
  have h := (((poisson_mean α).add ((poisson_hasSum α).mul_left (1 / 2))).mul_right hbar).mul_right ω
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro n
  rw [poisson_weight, energy]
  ring

theorem energy_variance (hbar ω : ℝ) (α : ℂ) :
    HasSum (fun n => (energy hbar ω n - meanEnergy hbar ω α) ^ 2 * ‖state α n‖ ^ 2)
      ((hbar * ω) ^ 2 * intensity α) := by
  refine ((poisson_variance α).mul_left ((hbar * ω) ^ 2)).congr_fun ?_
  intro n
  rw [poisson_weight, energy, meanEnergy]
  ring

theorem energy_second (hbar ω : ℝ) (α : ℂ) :
    HasSum (fun n => ‖(energy hbar ω n : ℂ) * state α n‖ ^ 2)
      ((hbar * ω) ^ 2 * (intensity α ^ 2 + 2 * intensity α + 1 / 4)) := by
  have h := (((poisson_second α).add (poisson_mean α)).add
    ((poisson_hasSum α).mul_left (1 / 4))).mul_left ((hbar * ω) ^ 2)
  rw [mul_one, add_assoc (intensity α ^ 2), ← two_mul] at h
  refine h.congr_fun ?_
  intro n
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, poisson_weight, energy]
  ring

theorem state_velocity_mem (ω : ℝ) (α : ℂ) :
    Memℓp (velocity (frequency ω) (state α)) 2 := by
  rw [mem_two_iff]
  simpa only [velocity, frequency, energy, norm_mul, norm_neg, Complex.norm_I, one_mul,
    mul_one] using (energy_second 1 ω α).summable

/-- Multiplication by energy on its maximal sequence domain. -/
def hamiltonian (hbar ω : ℝ) (v : Space)
    (hv : Summable (fun n => ‖(energy hbar ω n : ℂ) * v n‖ ^ 2)) : Space :=
  ⟨fun n => (energy hbar ω n : ℂ) * v n, (mem_two_iff _).mpr hv⟩

def orbit (ω : ℝ) (α : ℂ) (t : ℝ) : Space := flow (frequency ω) t (state α)

@[simp] theorem orbit_zero (ω : ℝ) (α : ℂ) : orbit ω α 0 = state α := flow_zero _ _

@[simp] theorem norm_orbit (ω : ℝ) (α : ℂ) (t : ℝ) : ‖orbit ω α t‖ = 1 :=
  (norm_flow _ _ _).trans (norm_state α)

theorem orbit_poisson (ω : ℝ) (α : ℂ) (t : ℝ) (n : ℕ) :
    ‖orbit ω α t n‖ ^ 2 = poisson α n := by
  rw [orbit, norm_flow_apply, poisson_weight]

theorem orbit_mem_energy_domain (hbar ω : ℝ) (α : ℂ) (t : ℝ) :
    Summable (fun n => ‖(energy hbar ω n : ℂ) * orbit ω α t n‖ ^ 2) := by
  simpa only [orbit, norm_mul, norm_flow_apply] using (energy_second hbar ω α).summable

theorem orbit_hasDerivAt (ω : ℝ) (α : ℂ) (t : ℝ) :
    HasDerivAt (orbit ω α)
      (flow (frequency ω) t ⟨velocity (frequency ω) (state α), state_velocity_mem ω α⟩) t :=
  flow_hasDerivAt _ _ _ _

/-- The Schrödinger equation in ℓ², including membership in the Hamiltonian domain. -/
theorem schrodinger (hbar ω : ℝ) (α : ℂ) (t : ℝ) :
    (I * hbar) • deriv (orbit ω α) t =
      hamiltonian hbar ω (orbit ω α t) (orbit_mem_energy_domain hbar ω α t) := by
  rw [(orbit_hasDerivAt ω α t).deriv]
  apply lp.ext
  funext n
  change I * hbar * (phase (frequency ω n) t * velocity (frequency ω) (state α) n) =
    (energy hbar ω n : ℂ) * (phase (frequency ω n) t * state α n)
  rw [velocity]
  have he : (energy hbar ω n : ℂ) = hbar * (frequency ω n : ℂ) := by
    unfold energy frequency
    push_cast
    ring
  rw [he]
  apply Complex.ext <;> simp <;> ring

/-- All stationary phases split into the ground-state phase and a power of the
phase for one quantum of excitation. -/
theorem phase_split (ω t : ℝ) (n : ℕ) :
    phase (frequency ω n) t = phase (ω / 2) t * phase ω t ^ n := by
  unfold phase frequency
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact coherent-state orbit, including the physically global phase. -/
theorem orbit_eq (ω : ℝ) (α : ℂ) (t : ℝ) :
    orbit ω α t = phase (ω / 2) t • state (phase ω t * α) := by
  have hi : intensity (phase ω t * α) = intensity α := by
    rw [intensity, norm_mul, norm_phase, one_mul, intensity]
  apply lp.ext
  funext n
  change phase (frequency ω n) t * amplitude α n =
    phase (ω / 2) t * amplitude (phase ω t * α) n
  rw [phase_split, amplitude, amplitude, hi, mul_pow]
  ring

theorem orbit_mem_domain (ω : ℝ) (α : ℂ) (t : ℝ) : orbit ω α t ∈ domain := by
  rw [orbit_eq]
  exact domain.smul_mem _ (state_mem_domain _)

def evolved (ω : ℝ) (α : ℂ) (t : ℝ) : domain := ⟨orbit ω α t, orbit_mem_domain ω α t⟩

theorem annihilation_orbit (ω : ℝ) (α : ℂ) (t : ℝ) :
    annihilation (evolved ω α t) = (phase ω t * α) • orbit ω α t := by
  apply (normalized_eigenstate_iff _ _ (norm_orbit ω α t)).mpr
  exact ⟨_, norm_phase _ _, orbit_eq ω α t⟩

theorem return_probability (ω : ℝ) (α : ℂ) (t : ℝ) :
    ‖⟪state α, orbit ω α t⟫_ℂ‖ ^ 2 = Real.exp (-‖α - phase ω t * α‖ ^ 2) := by
  rw [orbit_eq, inner_smul_right, norm_mul, norm_phase, one_mul, overlap_sq]

end QM.Coherent
end
