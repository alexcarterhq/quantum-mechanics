module

public import QM.Thermal.Fluctuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Thermodynamics at fixed Hamiltonian

The Boltzmann constant k and absolute temperature T are strictly positive.
Temperature derivatives are taken with H fixed. The physical entropy
carries the factor k, and the heat capacity carries energy per temperature.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

def inverseTemperature (k T : ℝ) : ℝ := (k * T)⁻¹

variable {k T : ℝ}

theorem inverseTemperature_pos (hk : 0 < k) (hT : 0 < T) : 0 < inverseTemperature k T :=
  inv_pos.mpr (mul_pos hk hT)

theorem inverseTemperature_deriv (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (inverseTemperature k) (-(k * T ^ 2)⁻¹) T := by
  refine (((hasDerivAt_id' T).const_mul k).inv (mul_pos hk hT).ne').congr_deriv ?_
  field_simp

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

def energyAt (H : HermitianMat d ℂ) (k T : ℝ) : ℝ := internalEnergy H (inverseTemperature k T)

def entropyAt (H : HermitianMat d ℂ) (k T : ℝ) : ℝ := k * Sᵥₙ (gibbs H (inverseTemperature k T))

def helmholtzAt (H : HermitianMat d ℂ) (k T : ℝ) : ℝ :=
  energyAt H k T - T * entropyAt H k T

def heatCapacity (H : HermitianMat d ℂ) (k T : ℝ) : ℝ := deriv (energyAt H k) T

theorem helmholtz_freeEnergy (H : HermitianMat d ℂ) (k T : ℝ) :
    helmholtzAt H k T = freeEnergy H (inverseTemperature k T) (gibbs H (inverseTemperature k T)) := by
  unfold helmholtzAt energyAt entropyAt internalEnergy freeEnergy inverseTemperature
  rw [div_inv_eq_mul]
  ring

theorem helmholtz_partition (H : HermitianMat d ℂ) (hk : 0 < k) (hT : 0 < T) :
    helmholtzAt H k T = -k * T * Real.log (partition H (inverseTemperature k T)) := by
  rw [helmholtz_freeEnergy, freeEnergy_gibbs H (inverseTemperature_pos hk hT).ne',
    inverseTemperature, div_inv_eq_mul]
  ring

theorem energyAt_deriv (H : HermitianMat d ℂ) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (energyAt H k) (variance H (inverseTemperature k T) / (k * T ^ 2)) T := by
  refine ((internalEnergy_deriv H _).comp T (inverseTemperature_deriv hk hT)).congr_deriv ?_
  rw [neg_mul_neg, div_eq_mul_inv]

theorem heatCapacity_fluctuation (H : HermitianMat d ℂ) (hk : 0 < k) (hT : 0 < T) :
    heatCapacity H k T = variance H (inverseTemperature k T) / (k * T ^ 2) :=
  (energyAt_deriv H hk hT).deriv

theorem heatCapacity_nonneg (H : HermitianMat d ℂ) (hk : 0 < k) (hT : 0 < T) :
    0 ≤ heatCapacity H k T := by
  rw [heatCapacity_fluctuation H hk hT]
  exact div_nonneg (variance_nonneg H _) (mul_pos hk (pow_pos hT _)).le

theorem heatCapacity_pos (H : HermitianMat d ℂ) (hH : ∀ E : ℝ, H ≠ E • (1 : HermitianMat d ℂ))
    (hk : 0 < k) (hT : 0 < T) : 0 < heatCapacity H k T := by
  rw [heatCapacity_fluctuation H hk hT]
  exact div_pos (variance_pos H hH _) (mul_pos hk (pow_pos hT _))

theorem entropyAt_deriv (H : HermitianMat d ℂ) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (entropyAt H k) (heatCapacity H k T / T) T := by
  refine (((entropy_deriv H _).comp T (inverseTemperature_deriv hk hT)).const_mul k).congr_deriv ?_
  rw [heatCapacity_fluctuation H hk hT]
  unfold inverseTemperature
  field_simp

theorem helmholtzAt_deriv (H : HermitianMat d ℂ) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (helmholtzAt H k) (-entropyAt H k T) T := by
  have h := energyAt_deriv H hk hT
  rw [← heatCapacity_fluctuation H hk hT] at h
  refine (h.sub ((hasDerivAt_id' T).mul (entropyAt_deriv H hk hT))).congr_deriv ?_
  field_simp
  ring

theorem energyAt_monotone (H : HermitianMat d ℂ) (hk : 0 < k) :
    MonotoneOn (energyAt H k) (Set.Ioi 0) := by
  intro T₁ h₁ T₂ _ hle
  apply internalEnergy_antitone H
  simpa only [inverseTemperature, one_div] using
    one_div_le_one_div_of_le (mul_pos hk h₁) (mul_le_mul_of_nonneg_left hle hk.le)

theorem entropyAt_monotone (H : HermitianMat d ℂ) (hk : 0 < k) :
    MonotoneOn (entropyAt H k) (Set.Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun t ht => (entropyAt_deriv H hk ht).continuousAt.continuousWithinAt)
    (f' := fun t => heatCapacity H k t / t)
  · exact fun _ ht => (entropyAt_deriv H hk (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    exact div_nonneg (heatCapacity_nonneg H hk ht') ht'.le

theorem helmholtzAt_antitone (H : HermitianMat d ℂ) (hk : 0 < k) :
    AntitoneOn (helmholtzAt H k) (Set.Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun t ht => (helmholtzAt_deriv H hk ht).continuousAt.continuousWithinAt)
    (f' := fun t => -entropyAt H k t)
  · exact fun _ ht => (helmholtzAt_deriv H hk (interior_subset ht)).hasDerivWithinAt
  · exact fun _ _ => neg_nonpos.mpr (mul_nonneg hk.le (Sᵥₙ_nonneg _))

end QM.Thermal
end
