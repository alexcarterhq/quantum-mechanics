module

public import QM.Adiabatic.Scaled
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Uniform adiabatic estimates in the rotating-spin model

The limit filter sends the first coordinate τ to infinity while leaving
the second coordinate s completely unrestricted.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin Filter Asymptotics
open scoped Topology

def runtimeLimit : Filter (ℝ × ℝ) := comap Prod.fst atTop

theorem tendsto_runtime : Tendsto (fun x : ℝ × ℝ => x.1) runtimeLimit atTop :=
  tendsto_comap

theorem uniform_projection_isBigO {ω : ℝ} (hw : 0 < ω) (θ : ℝ) :
    (fun x : ℝ × ℝ => scaledError ω θ x.1 x.2) =O[runtimeLimit]
      (fun x => 1 / x.1) := by
  refine IsBigO.of_bound (|θ| / ω) ?_
  filter_upwards [tendsto_runtime.eventually (eventually_gt_atTop 0)] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hx)]
  exact runtime_projection_bound hw θ hx _

theorem uniform_excitation_isBigO {ω : ℝ} (hw : 0 < ω) (θ : ℝ) (v : Space)
    (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    (fun x : ℝ × ℝ => transition ω θ x.1 x.2 v) =O[runtimeLimit]
      (fun x => 1 / x.1 ^ 2) := by
  refine IsBigO.of_bound ((θ / ω) ^ 2) ?_
  filter_upwards [tendsto_runtime.eventually (eventually_gt_atTop 0)] with x hx
  have hp : 0 ≤ transition ω θ x.1 x.2 v := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg _))]
  exact runtime_excitation_bound hw θ hx _ v hv hn

theorem tendsto_projection {ω : ℝ} (hw : 0 < ω) (θ : ℝ) :
    Tendsto (fun x : ℝ × ℝ => scaledError ω θ x.1 x.2) runtimeLimit (𝓝 0) :=
  (uniform_projection_isBigO hw θ).trans_tendsto (tendsto_const_nhds.div_atTop tendsto_runtime)

theorem tendsto_excitation {ω : ℝ} (hw : 0 < ω) (θ : ℝ) (v : Space)
    (hv : ground θ 0 v = v) (hn : ‖v‖ = 1) :
    Tendsto (fun x : ℝ × ℝ => transition ω θ x.1 x.2 v) runtimeLimit (𝓝 0) :=
  (uniform_excitation_isBigO hw θ v hv hn).trans_tendsto
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_runtime))

end QM.Adiabatic
end
