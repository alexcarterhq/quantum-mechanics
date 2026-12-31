module

public import QM.Adiabatic.Berry
import Mathlib.Tactic.NormNum

/-!
# Reading the geometric sign by interference

The two amplitudes after a balanced split and recombination are (v±w)/2.
The reference arm carries v and the other carries a spin w with its
dynamical phase compensated. Only the relative phase affects the outputs.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin Filter
open scoped Topology

def sumPort (v w : Space) : ℝ := ‖v + w‖ ^ 2 / 4

def differencePort (v w : Space) : ℝ := ‖v - w‖ ^ 2 / 4

theorem ports_normalized (v w : Space) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    sumPort v w + differencePort v w = 1 := by
  rw [sumPort, differencePort, ← add_div, parallelogram_law_with_norm ℂ, hv, hw]
  norm_num

theorem ports_equal (v : Space) (hv : ‖v‖ = 1) :
    sumPort v v = 1 ∧ differencePort v v = 0 := by
  have hd : differencePort v v = 0 := by simp [differencePort]
  exact ⟨by simpa only [hd, add_zero] using ports_normalized v v hv hv, hd⟩

theorem ports_opposite (v : Space) (hv : ‖v‖ = 1) :
    sumPort v (-v) = 0 ∧ differencePort v (-v) = 1 := by
  have hs : sumPort v (-v) = 0 := by simp [sumPort]
  exact ⟨hs, by simpa only [hs, zero_add] using ports_normalized v (-v) hv ((norm_neg v).trans hv)⟩

theorem parallel_interference {Ω t : ℝ} (ht : Ω * t = 2 * Real.pi) {ψ : ℝ → Space}
    (hψ : Horizontal (ground Ω) ψ) (hn : ‖ψ 0‖ = 1) :
    sumPort (ψ 0) (ψ t) = 0 ∧ differencePort (ψ 0) (ψ t) = 1 := by
  rw [horizontal_cycle ht hψ]
  exact ports_opposite _ hn

theorem adiabatic_interference {ω : ℝ} (hw : 0 < ω) (v : Space) (hv : zMinus v = v)
    (hn : ‖v‖ = 1) :
    Tendsto (fun τ => sumPort v (compensated ω (2 * Real.pi) τ 1 v)) atTop (𝓝 0) ∧
    Tendsto (fun τ => differencePort v (compensated ω (2 * Real.pi) τ 1 v)) atTop (𝓝 1) := by
  have hb := berry_limit hw v hv
  have hc : Tendsto (fun _ : ℝ => v) atTop (𝓝 v) := tendsto_const_nhds
  have ha : Tendsto (fun τ => sumPort v (compensated ω (2 * Real.pi) τ 1 v)) atTop
      (𝓝 (sumPort v (-v))) := ((hc.add hb).norm.pow 2).div_const 4
  have hd : Tendsto (fun τ => differencePort v (compensated ω (2 * Real.pi) τ 1 v)) atTop
      (𝓝 (differencePort v (-v))) := ((hc.sub hb).norm.pow 2).div_const 4
  rw [(ports_opposite v hn).1] at ha
  rw [(ports_opposite v hn).2] at hd
  exact ⟨ha, hd⟩

end QM.Adiabatic
end
