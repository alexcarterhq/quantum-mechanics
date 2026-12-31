module

public import QM.WaveOperators.DollardCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Convergence and quantitative error on Dollard tests

The exact tail integral of `(1+log² t)/t²` is
`(log² t + 2 log t + 3)/t`. The difference between the prepared
comparison and the modified free path costs `(1+log² t)/t`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

def speed (t : ℝ) : ℝ := (1 + Real.log t ^ 2) / t ^ 2

def tail (t : ℝ) : ℝ := (Real.log t ^ 2 + 2 * Real.log t + 3) / t

def screenLoss (t : ℝ) : ℝ := (1 + Real.log t ^ 2) / t

theorem tail_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => -tail s) (speed t) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hd := ((((hl.pow 2).add (hl.const_mul 2)).add_const 3).div
    (hasDerivAt_id' t) ht.ne').neg
  convert hd using 1
  · rfl
  unfold speed
  simp only [Pi.add_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem logSq_limit :
    Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
  simpa only [Real.rpow_one, Real.rpow_two] using
    (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero

theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun t : ℝ => 3 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun t => (Real.log t ^ 2 + 2 * Real.log t + 3) / t) atTop (𝓝 0)
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
    (logSq_limit.add (h₁.const_mul 2)).add h₂

theorem screenLoss_limit : Tendsto screenLoss atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun t => (1 + Real.log t ^ 2) / t) atTop (𝓝 0)
  simpa only [add_div, zero_add] using h₁.add logSq_limit

theorem speed_integrable {t : ℝ} (ht : 0 < t) : IntegrableOn speed (Ioi t) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (fun r hr => tail_derivative
    (ht.trans_le (show t ≤ r from hr))) (fun r _ => ?_) tail_limit.neg
  unfold speed
  positivity

theorem speed_integral {t : ℝ} (ht : 0 < t) : ∫ r in Ioi t, speed r = tail t := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r hr => tail_derivative
    (ht.trans_le (show t ≤ r from hr))) (speed_integrable ht) tail_limit.neg]
  ring

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A

/-- The physical comparison family for the Coulomb wave operators. -/
def compare (t : ℝ) : H →L[ℂ] H :=
  ((atom A).U (-(d.time t))).comp ((((P).reference 3).U (d.time t)).comp
    ((F).symm.toLinearIsometry.toContinuousLinearMap.comp
      (((modifier A).U (d.time (Real.log t))).comp
        (F).toLinearIsometry.toContinuousLinearMap)))

theorem compare_apply (t : ℝ) (x : H) :
    compare A d t x = (atom A).U (-(d.time t)) (reference A d t x) := rfl

theorem compare_norm (t : ℝ) (x : H) : ‖compare A d t x‖ = ‖x‖ := by
  rw [compare_apply, Dynamics.norm, reference_norm]

theorem compare_dist (t : ℝ) (x y : H) :
    dist (compare A d t x) (compare A d t y) = dist x y := by
  rw [dist_eq_norm, ← map_sub, compare_norm, dist_eq_norm]

namespace Test

variable (u : Test)

/-- State-dependent constant in both comparison estimates. -/
def cost : ℝ := (P).velocityScale⁻¹ * u.momentBound A

theorem trajectory_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (deriv (u.trajectory A d)) (Ioi t) := by
  refine ((speed_integrable ht).const_mul (u.cost A)).mono'
    (stronglyMeasurable_deriv _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact u.trajectory_speed A d (ht.trans hr)

theorem trajectory_converges :
    ∃ y, Tendsto (u.trajectory A d) atTop (𝓝 y) :=
  ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun _ hr => (u.trajectory_derivative A d (zero_lt_one.trans hr)).differentiableAt.hasDerivAt)
    (u.trajectory_integrable A d zero_lt_one)⟩

theorem trajectory_error {y : H} (hy : Tendsto (u.trajectory A d) atTop (𝓝 y))
    {t : ℝ} (ht : 0 < t) : ‖y - u.trajectory A d t‖ ≤ u.cost A * tail t := by
  have hi := u.trajectory_integrable A d ht
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r hr =>
    (u.trajectory_derivative A d (ht.trans_le hr)).differentiableAt.hasDerivAt) hi hy
  rw [← he, ← speed_integral ht, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi.norm
    ((speed_integrable ht).const_mul (u.cost A)) measurableSet_Ioi
    fun r hr => u.trajectory_speed A d (ht.trans hr))

theorem preparation_error {t : ℝ} (ht : 0 < t) :
    ‖u.trajectory A d t - compare A d t u.state‖ ≤ u.cost A * screenLoss t := by
  rw [trajectory, comparison_apply, compare_apply, reference, u.fourier_state,
    ← map_sub, Dynamics.norm, ← map_sub, Dynamics.norm, prepared, prepare]
  refine (chirp_graph_error _ ⟨_, u.profile_domain A d t⟩).trans ?_
  rw [abs_neg, Particle.flight, abs_inv, abs_mul, abs_of_pos (P).velocityScale_pos,
    d.abs_time, abs_of_pos ht]
  have hp := (P).velocityScale_pos
  refine (mul_le_mul_of_nonneg_left (u.profile_bound A d t) (by positivity)).trans_eq ?_
  rw [cost, screenLoss, mul_inv]
  ring

theorem comparison_converges {y : H} (hy : Tendsto (u.trajectory A d) atTop (𝓝 y)) :
    Tendsto (fun t => compare A d t u.state) atTop (𝓝 y) := by
  refine hy.congr_dist ?_
  have ht := screenLoss_limit.const_mul (u.cost A)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht'
  rw [dist_eq_norm]
  exact u.preparation_error A d ht'

end Test
end QM.WaveOperators.Dollard
