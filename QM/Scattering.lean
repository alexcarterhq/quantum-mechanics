module

public import QM.Scattering.UnitIncident
public import QM.Scattering.Width
public import QM.Scattering.Energy
public import Physlib.QuantumMechanics.PoschlTeller.Scattering
import Mathlib.Tactic.Ring

/-!
# One-dimensional stationary scattering

The rectangular barrier gives tunneling below the threshold and discrete
transmission resonances above it. The integer Pöschl–Teller family has a
transmission amplitude of unit magnitude for every positive wave number.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering.Well

open QuantumMechanics Filter
open scoped Topology

variable (Q : PoschlTeller) (k : ℝ)

def incoming : ℂ := (Q.polyScattering k Q.N).eval (-1)
def outgoing : ℂ := (Q.polyScattering k Q.N).eval 1

/-- Quotient of the two asymptotic plane-wave coefficients. -/
def phase : ℂ := outgoing Q k / incoming Q k

theorem incoming_ne : incoming Q k ≠ 0 := Q.polyScattering_eval_neg_one_ne_zero k Q.N

theorem asymptotic_norms : ‖outgoing Q k‖ = ‖incoming Q k‖ := by
  rw [outgoing, incoming, Q.polyScattering_eval_one, Q.polyScattering_eval_neg_one,
    Complex.norm_prod, Complex.norm_prod]
  apply Finset.prod_congr rfl
  intro j _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]

theorem phase_norm : ‖phase Q k‖ = 1 := by
  rw [phase, norm_div, asymptotic_norms, div_self (norm_ne_zero_iff.mpr (incoming_ne Q k))]

theorem phase_product :
    phase Q k = ∏ j ∈ Finset.range Q.N,
      ((k : ℂ) + Complex.I * (((j : ℂ) + 1) * Q.κ)) /
      ((k : ℂ) - Complex.I * (((j : ℂ) + 1) * Q.κ)) := by
  rw [phase, outgoing, incoming, Q.polyScattering_eval_one,
    Q.polyScattering_eval_neg_one, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_div_mul_left _ _ Complex.I_ne_zero]
  congr 1 <;> apply Complex.ext <;> simp

/-- Strip off the free oscillation and normalize the incoming amplitude to one. -/
def envelope (x : ℝ) : ℂ :=
  Q.waveOfPoly k (Q.polyScattering k Q.N) x * Complex.exp (-(k * x * Complex.I)) /
    incoming Q k

theorem envelope_left : Tendsto (envelope Q k) atBot (𝓝 1) := by
  have h : Tendsto (envelope Q k) atBot (𝓝 (incoming Q k / incoming Q k)) :=
    (Q.tendsto_waveOfPoly_mul_exp_atBot k (Q.polyScattering k Q.N)).div_const (incoming Q k)
  rw [div_self (incoming_ne Q k)] at h
  exact h

theorem envelope_right : Tendsto (envelope Q k) atTop (𝓝 (phase Q k)) :=
  (Q.tendsto_waveOfPoly_mul_exp_atTop k (Q.polyScattering k Q.N)).div_const (incoming Q k)

theorem unit_transmission (Q : PoschlTeller) :
    Q.toSpaceDQuantumSystem.IsReflectionless ∧ ∀ k : ℝ, 0 < k → ‖phase Q k‖ ^ 2 = 1 := by
  refine ⟨Q.isReflectionless, fun k _ => ?_⟩
  rw [phase_norm, one_pow]

end QM.Scattering.Well
end
