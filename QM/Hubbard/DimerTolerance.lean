module

public import QM.Hubbard.Score
public import QM.Hubbard.DimerBell
public import QM.Hubbard.DimerCalibration
import Mathlib.Tactic.Linarith

/-!
# A simultaneous tolerance for a microscopic Bell experiment

The four actual analyzer directions may all differ from the target
directions. The initial ket, interaction, hopping and time may vary
jointly. All outcomes are counted, including leakage to charge states.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (τ)

def measuredScore (v : Vec) (A B : Bool → Bell.Setting) : ℝ :=
  score (0 : Site) 1 v A B

theorem ideal_score : measuredScore (register Bell.phi) Bell.alice Bell.bob = 2 * Real.sqrt 2 := by
  rw [measuredScore, score, ← Bell.chsh_from_joint]
  apply congrArg Bell.chsh
  funext i j
  rw [correlation]
  apply congrArg Bell.productAverage
  funext s u
  change ‖jointEvent (Bell.alice i) (Bell.bob j) s u (register Bell.phi)‖ ^ 2 = _
  rw [jointEvent_register, register_norm, Bell.joint_born]

/-- Twice the sum of the four chordal deviations of the settings. -/
def detectorBudget (A B : Bool → Bell.Setting) : ℝ :=
  2 * ∑ i, (chord (A i) (Bell.alice i) + chord (B i) (Bell.bob i))

theorem state_setting_error (v : Vec) (hv : ‖v‖ = 1) (A B : Bool → Bell.Setting) :
    |measuredScore v A B - 2 * Real.sqrt 2| ≤
      8 * ‖v - register Bell.phi‖ + detectorBudget A B := by
  rw [← ideal_score]
  exact score_error (by decide : (0 : Site) ≠ 1) v _ hv (by simp) A B _ _

theorem calibration_error (h : Hbar) (t U s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : Vec) (hv : ‖v‖ = 1) (A B : Bool → Bell.Setting) :
    |measuredScore (prepared h t U s v) A B - 2 * Real.sqrt 2| ≤
      8 * preparationBudget h t U s ε v + detectorBudget A B := by
  refine (state_setting_error _ ((prepared_norm h t U s v).trans hv) A B).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (preparation_error h t U s hε v)
    (by norm_num)) le_rfl

theorem robust_violation (h : Hbar) (t U s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : Vec) (hv : ‖v‖ = 1) (A B : Bool → Bell.Setting)
    (hbudget : 8 * preparationBudget h t U s ε v + detectorBudget A B < 2 * Real.sqrt 2 - 2) :
    2 < measuredScore (prepared h t U s v) A B := by
  linarith [(abs_le.mp (calibration_error h t U s hε v hv A B)).1]

/-- One simultaneous sufficient tolerance, in dimensionless units.
Each area tolerance is an absolute error of 0.01 ħ. -/
theorem explicit_tolerance (h : Hbar) (t U s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : Vec) (hv : ‖v‖ = 1) (A B : Bool → Bell.Setting)
    (hinput : ‖v-e 2‖ ≤ 1/100)
    (ht : |s*t - τ h ε * (Real.sqrt 3 * ε)| ≤ h.val/100)
    (hu : |s*U - τ h ε * (4*ε)| ≤ h.val/100)
    (ha : ∀ i, chord (A i) (Bell.alice i) ≤ 1/20)
    (hb : ∀ i, chord (B i) (Bell.bob i) ≤ 1/20) :
    2 < measuredScore (prepared h t U s v) A B := by
  refine robust_violation h t U s hε v hv A B ?_
  have hp : preparationBudget h t U s ε v ≤ 1/20 := by
    rw [preparationBudget, ← le_sub_iff_add_le', div_le_iff₀ h.property]
    linarith [mul_le_mul_of_nonneg_right hinput h.property.le]
  have hd : detectorBudget A B ≤ 2/5 := by
    rw [detectorBudget, Fintype.sum_bool]
    linarith only [ha true, ha false, hb true, hb false]
  have hs : 7/5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

open MeasureTheory

theorem excludes_local_model {v : Vec} {A B : Bool → Bell.Setting}
    (hscore : 2 < measuredScore v A B)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a c : Bool → Ω → ℝ)
    (hma : ∀ i, Measurable (a i)) (hmc : ∀ j, Measurable (c j))
    (ha : ∀ i l, |a i l| ≤ 1) (hc : ∀ j l, |c j l| ≤ 1) :
    Bell.classicalCorrelation μ a c ≠
      (fun i j => correlation (0 : Site) 1 v (A i) (B j)) := by
  intro he
  have h := Bell.classical_bound μ a c hma hmc ha hc
  rw [he] at h
  exact hscore.not_ge ((le_abs_self _).trans h)

end Dimer

end QM.Hubbard
end
