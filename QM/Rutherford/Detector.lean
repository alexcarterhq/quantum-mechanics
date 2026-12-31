module

public import QM.Rutherford.Differential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Angular acceptance of a finite detector and the forward divergence
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory Filter Set
open scoped Topology Real

/-- Cross section between two polar angles, with full azimuthal acceptance.
The formulae below assume a strictly positive lower angle. -/
def annulus (ρ η α β : ℝ) : ℝ :=
  ∫ θ in α..β, 2 * π * Real.sin θ * differential ρ η (shiftAngle θ)

theorem shiftAngle_deriv (θ : ℝ) :
    HasDerivAt shiftAngle (Real.sin θ / 2) θ := by
  have he : shiftAngle = fun θ => (1-Real.cos θ)/2 := funext shiftAngle_eq
  rw [he]
  simpa using ((Real.hasDerivAt_cos θ).const_sub 1).div_const 2

theorem ring_deriv {ρ : ℝ} (hr : 0 < ρ) (η : ℝ) {θ : ℝ} (ht : 0 < θ) (hp : θ ≤ π) :
    HasDerivAt (fun t => -(π * η^2 / ρ^2) * (shiftAngle t)⁻¹)
      (2 * π * Real.sin θ * differential ρ η (shiftAngle θ)) θ := by
  have hu := shiftAngle_pos ht hp
  have hd := ((shiftAngle_deriv θ).inv hu.ne').const_mul (-(π * η^2 / ρ^2))
  rw [differential_eq hr _ hu]
  convert hd using 1
  field_simp

theorem annulus_integrable {ρ : ℝ} (hr : 0 < ρ) (η : ℝ)
    {α β : ℝ} (ha : 0 < α) (hab : α ≤ β) (hb : β ≤ π) :
    IntervalIntegrable (fun θ => 2 * π * Real.sin θ * differential ρ η (shiftAngle θ))
      volume α β := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hs : Continuous shiftAngle := continuous_iff_continuousAt.mpr
    (fun t => (shiftAngle_deriv t).continuousAt)
  have hc : ContinuousOn (fun θ => 2 * π * Real.sin θ * (η / (2 * ρ * shiftAngle θ))^2)
      (Icc α β) := by
    refine (continuous_const.mul Real.continuous_sin).continuousOn.mul
      ((continuousOn_const.div (continuous_const.mul hs).continuousOn (fun θ hθ => ?_)).pow 2)
    exact (mul_pos (mul_pos zero_lt_two hr) (shiftAngle_pos (ha.trans_le hθ.1)
      (hθ.2.trans hb))).ne'
  exact hc.congr (fun θ hθ => by
    rw [differential_eq hr _ (shiftAngle_pos (ha.trans_le hθ.1) (hθ.2.trans hb))])

/-- Exact acceptance integral. This retains the solid-angle Jacobian. -/
theorem annulus_eq {ρ : ℝ} (hr : 0 < ρ) (η : ℝ)
    {α β : ℝ} (ha : 0 < α) (hab : α ≤ β) (hb : β ≤ π) :
    annulus ρ η α β =
      π * η^2 / ρ^2 * ((shiftAngle α)⁻¹ - (shiftAngle β)⁻¹) := by
  have hd : ∀ t ∈ uIcc α β, HasDerivAt (fun x => -(π * η^2 / ρ^2) * (shiftAngle x)⁻¹)
      (2 * π * Real.sin t * differential ρ η (shiftAngle t)) t := by
    rw [uIcc_of_le hab]
    exact fun _ ht => ring_deriv hr η (ha.trans_le ht.1) (ht.2.trans hb)
  rw [annulus,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (annulus_integrable hr η ha hab hb)]
  ring

theorem shiftAngle_right : Tendsto shiftAngle (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := (shiftAngle_deriv 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show shiftAngle 0 = 0 by simp [shiftAngle]] at ht
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds Real.pi_pos)] with θ ht hp
    exact shiftAngle_pos ht (le_of_lt hp)

/-- There is no finite total cross section for a nonzero Coulomb charge. -/
theorem annulus_diverges {ρ η β : ℝ} (hr : 0 < ρ) (he : η ≠ 0) (hb : 0 < β) (hp : β ≤ π) :
    Tendsto (fun α => annulus ρ η α β) (𝓝[>] 0) atTop := by
  have hd := shiftAngle_right.inv_tendsto_nhdsGT_zero
  have ht : Tendsto (fun α => (shiftAngle α)⁻¹ - (shiftAngle β)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [hd.eventually (eventually_ge_atTop (y + (shiftAngle β)⁻¹))] with x hx
    exact le_sub_iff_add_le.mpr hx
  have hs := ht.const_mul_atTop (show 0 < π * η^2 / ρ^2 by positivity)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hb)] with α ha hab
  exact (annulus_eq hr η ha (le_of_lt hab) hp).symm

end QM.Rutherford
