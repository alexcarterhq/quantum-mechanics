module

public import QM.WaveOperators.DollardScattering
public import QM.Coulomb.Ionization
import Mathlib.Tactic.Linarith

/-!
# One moving aperture separates bound and scattering components

The ball radius tends to infinity but grows sublinearly with elapsed
time. At either temporal end the inner branch tends in norm to the
evolving bound component and the outer branch to the evolving continuum
component, whenever that component has a Dollard asymptote.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Metric
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A

/-- No atom at zero velocity. The convergence holds for arbitrary
radii tending to zero. -/
theorem slow_limit (x : H) :
    Tendsto (fun r => ((P).velocityLaw x).real (ball 0 r)) (𝓝 0) (𝓝 0) := by
  let B (r : ℝ) := (P).velocity ⁻¹' ball (0 : Space 3) r
  have hb (r : ℝ) : MeasurableSet (B r) := measurableSet_ball.preimage ((P).velocity_measurable 3)
  let f := fun ξ : Space 3 => ‖F x ξ‖ ^ 2
  have hi : Integrable f := (Lp.memLp (F x)).norm.integrable_sq
  have ht : Tendsto (fun r => ∫ ξ, (B r).indicator f ξ) (𝓝 0)
      (𝓝 (∫ _ : Space 3, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence f _ _ hi
    · filter_upwards [ae_nonzero] with ξ hξ
      have hp : 0 < ‖(P).velocity ξ‖ :=
        norm_pos_iff.mpr (smul_ne_zero (P).velocityScale_pos.ne' hξ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [gt_mem_nhds hp] with r hr
      have hn : ξ ∉ B r := by
        simpa only [B, mem_preimage, mem_ball, dist_zero_right] using (not_lt.mpr hr.le)
      rw [indicator_of_notMem hn]
    · exact Eventually.of_forall fun r => (hi.indicator (hb r)).aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall fun ξ => by
        by_cases h : ξ ∈ B r
        · rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem h, norm_zero]
          exact sq_nonneg _
  rw [integral_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [integral_indicator (hb r),
    (P).velocityLaw_real (E := ball (0 : Space 3) r) measurableSet_ball x]
  exact (density_real _ (hb r)).symm

theorem flight_ball {t : ℝ} (ht : 0 < t) (R : ℝ) :
    flightEvent (d.time t) (ball (0 : Space 3) (R / t)) = ball 0 R := by
  have hs : ‖d.time t‖ = t := by
    cases d <;> simp [Direction.time, abs_of_pos ht]
  ext q
  simp only [flightEvent, mem_preimage, mem_ball, dist_zero_right, norm_smul, norm_inv, hs,
    ← div_eq_inv_mul, div_lt_div_iff_of_pos_right ht]

variable (x : H) {R : ℝ → ℝ}

/-- Escape from any sublinearly growing ball, with no lower growth
condition and no velocity gap assumed. -/
theorem sublinear_escape (hR : Tendsto (fun t => R t / t) atTop (𝓝 0)) :
    Tendsto (fun t => ‖Coulomb.inside (R t)
      (Coulomb.propagator A (d.time t) (wave A d x))‖) atTop (𝓝 0) := by
  have hl := (slow_limit A x).comp hR
  have hm : Tendsto (fun t => ‖Coulomb.inside (R t)
      (Coulomb.propagator A (d.time t) (wave A d x))‖ ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [flight_uniform A d x (half_pos hε), eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp hl (ε/2) (half_pos hε)] with t h ht h₀
    have hh := h (ball 0 (R t / t)) measurableSet_ball
    rw [flight_ball d ht, ← Real.dist_eq] at hh
    rw [Coulomb.inside, detector_weight]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hh h₀).trans_eq (add_halves ε))
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hm.sqrt

theorem bound_outside (hr : Tendsto R atTop atTop) :
    Tendsto (fun t => ‖Coulomb.outside (R t)
      (Coulomb.propagator A (d.time t) (Coulomb.boundFilter A x))‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr.eventually (Coulomb.bound_tight A x hε)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact ht (d.time t)

/-- The component inside the aperture, already at the observation time. -/
theorem aperture_bound_of_range (hx : Coulomb.continuumFilter A x ∈ scatteringSpace A d)
    (hr : Tendsto R atTop atTop) (hR : Tendsto (fun t => R t / t) atTop (𝓝 0)) :
    Tendsto (fun t => Coulomb.inside (R t) (Coulomb.propagator A (d.time t) x) -
      Coulomb.propagator A (d.time t) (Coulomb.boundFilter A x)) atTop (𝓝 0) := by
  have hc := sublinear_escape A d (back A d (Coulomb.continuumFilter A x)) hR
  rw [(reconstruct_iff A d _).mpr hx] at hc
  have hb := hc.add (bound_outside A d x hr)
  rw [add_zero] at hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hb
  let y := Coulomb.propagator A (d.time t) (Coulomb.boundFilter A x)
  let z := Coulomb.propagator A (d.time t) (Coulomb.continuumFilter A x)
  have he : Coulomb.inside (R t) (Coulomb.propagator A (d.time t) x) - y =
      Coulomb.inside (R t) z - Coulomb.outside (R t) y := by
    rw [← Coulomb.propagate_split A x, map_add]
    change Coulomb.inside (R t) y + Coulomb.inside (R t) z - y = _
    nth_rw 2 [← Coulomb.inside_add_outside (R t) y]
    abel
  rw [he]
  exact norm_sub_le _ _

theorem aperture_continuum_of_range (hx : Coulomb.continuumFilter A x ∈ scatteringSpace A d)
    (hr : Tendsto R atTop atTop) (hR : Tendsto (fun t => R t / t) atTop (𝓝 0)) :
    Tendsto (fun t => Coulomb.outside (R t) (Coulomb.propagator A (d.time t) x) -
      Coulomb.propagator A (d.time t) (Coulomb.continuumFilter A x)) atTop (𝓝 0) := by
  have h := (aperture_bound_of_range A d x hx hr hR).neg
  rw [neg_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  have hi := Coulomb.inside_add_outside (R t) (Coulomb.propagator A (d.time t) x)
  have he := Coulomb.propagate_split A x (d.time t)
  rw [← sub_eq_of_eq_add' hi.symm, ← sub_eq_of_eq_add' he.symm]
  abel

end QM.WaveOperators.Dollard
