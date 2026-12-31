module

public import QM.WaveOperators.RadialHolomorphic
import Mathlib.Tactic.Ring

/-!
# Differentiation on a compact spectral window

A jointly continuous complex multiplier and its parameter derivative
are uniformly bounded locally in the parameter on each compact spectral
window. We differentiate their action on a moving `L²` vector in the
strong topology.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace Classical

namespace QM.WaveOperators.Dollard.Laplace

local notation "H" => SpaceDHilbertSpace 3

/-- A continuous scalar family, restricted to a compact window of radii. -/
structure Field (S : Set ℝ) where
  val : ℂ → ℝ → ℂ
  continuous : ContinuousOn (fun p : ℂ × ℝ => val p.1 p.2) (right ×ˢ S)

namespace Field

variable {S : Set ℝ} (f g : Field S) (hs : IsCompact S)

theorem slice {z : ℂ} (hz : z ∈ right) : ContinuousOn (f.val z) S :=
  f.continuous.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hz,h⟩)

theorem clip_measurable {z : ℂ} (hz : z ∈ right) (h : MeasurableSet S) :
    Measurable (S.indicator (f.val z)) := by
  classical
  have he : S.indicator (f.val z) = S.piecewise (f.val z) (fun _ => 0) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [he]
  exact (f.slice hz).measurable_piecewise continuousOn_const h

include hs in
theorem clip_bounded {z : ℂ} (hz : z ∈ right) :
    ∃ C : ℝ, ∀ r, ‖S.indicator (f.val z) r‖ ≤ C := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (f.slice hz)
  refine ⟨max C 0,fun r => ?_⟩
  by_cases hr : r ∈ S
  · rw [indicator_of_mem hr]
    exact (hC r hr).trans (le_max_left _ _)
  · rw [indicator_of_notMem hr,norm_zero]
    exact le_max_right _ _

def clip (z : ℂ) : Channel.BorelMultiplier :=
  if hz : z ∈ right then
    ⟨S.indicator (f.val z), f.clip_measurable hz hs.measurableSet, f.clip_bounded hs hz⟩
  else ⟨fun _ => 0,measurable_const,0,fun _ => (norm_zero).le⟩

theorem clip_eq {z : ℂ} (hz : z ∈ right) :
    (f.clip hs z).val = S.indicator (f.val z) := by rw [clip,dite_eq_left hz]

def op (z : ℂ) : H →L[ℂ] H :=
  (f.clip hs z).multiply waveNumber_continuous.measurable

theorem op_ae {z : ℂ} (hz : z ∈ right) (v : H) :
    f.op hs z v =ᵐ[volume] fun ξ => S.indicator (f.val z) (waveNumber ξ) * v ξ := by
  refine ((f.clip hs z).multiply_ae waveNumber_continuous.measurable v).trans ?_
  rw [f.clip_eq hs hz]

include hs in
theorem local_bound {D : Set ℂ} (hc : IsCompact D) (hd : D ⊆ right) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ r, ‖S.indicator (f.val z) r‖ ≤ ‖(C : ℂ)‖ := by
  obtain ⟨C,hC⟩ := (hc.prod hs).exists_bound_of_continuousOn
    (f.continuous.mono (prod_mono hd (Subset.rfl)))
  refine ⟨C,fun z hz r => ?_⟩
  by_cases hr : r ∈ S
  · rw [indicator_of_mem hr,Complex.norm_real,Real.norm_eq_abs]
    exact (hC (z,r) ⟨hz,hr⟩).trans (le_abs_self _)
  · rw [indicator_of_notMem hr,norm_zero]
    exact norm_nonneg _

theorem uniform_bound {z : ℂ} (hz : z ∈ right) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ u : H, ‖f.op hs w u‖ ≤ C * ‖u‖ := by
  obtain ⟨ε,hε,hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (right_open.mem_nhds hz)
  obtain ⟨C,hC⟩ := f.local_bound hs (isCompact_closedBall z ε) hε'
  refine ⟨‖(C : ℂ)‖,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds z hε] with w hw u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [f.op_ae hs (hε' hw) u] with ξ h
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ hw _) (norm_nonneg _)

variable (hd : ∀ z ∈ right, ∀ r ∈ S, HasDerivAt (fun w => f.val w r) (g.val z r) z)

include hd in
theorem scalar_derivative {z : ℂ} (hz : z ∈ right) (r : ℝ) :
    HasDerivAt (fun w => S.indicator (f.val w) r) (S.indicator (g.val z) r) z := by
  by_cases hr : r ∈ S
  · simpa only [indicator_of_mem hr] using hd z hz r hr
  · simp only [indicator_of_notMem hr]
    exact hasDerivAt_const _ _

include hd in
theorem strong_derivative {z : ℂ} (hz : z ∈ right) (v : H) :
    HasDerivAt (fun w => f.op hs w v) (g.op hs z v) z := by
  obtain ⟨ε,hε,hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (right_open.mem_nhds hz)
  obtain ⟨C,hC⟩ := g.local_bound hs (isCompact_closedBall z ε) hε'
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.closedBall z ε :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.closedBall_mem_nhds z hε)
  have hd' (ξ : Space 3) (w : ℂ) (hw : w ∈ right) :
      HasDerivAt (fun u => S.indicator (f.val u) (waveNumber ξ) * v ξ)
        (S.indicator (g.val w) (waveNumber ξ) * v ξ) w :=
    (f.scalar_derivative g hd hw _).mul_const _
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  refine tendsto_L2 (fun w ξ => _root_.slope
    (fun u => S.indicator (f.val u) (waveNumber ξ) * v ξ) z w)
    ((Lp.memLp v).const_mul (C : ℂ)) ?_ ?_ ?_
  · filter_upwards [hev] with w hw
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (w-z)⁻¹ (f.op hs w v - f.op hs z v),
      Lp.coeFn_sub (f.op hs w v) (f.op hs z v),f.op_ae hs hz v,f.op_ae hs (hε' hw) v]
      with ξ hm hsub hz' hw'
    simp only [hm,hsub,Pi.smul_apply,Pi.sub_apply,hz',hw',slope_def_module]
  · filter_upwards [hev,self_mem_nhdsWithin] with w hw hne
    refine Eventually.of_forall fun ξ => ?_
    refine slope_bound (f' := fun u => S.indicator (g.val u) (waveNumber ξ) * v ξ)
      (convex_closedBall z ε) (fun u hu => hd' ξ u (hε' hu)) ?_
      (Metric.mem_closedBall_self hε.le) hw hne
    intro u hu
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC u hu _) (norm_nonneg _)
  · filter_upwards [g.op_ae hs hz v] with ξ h
    rw [h]
    exact hasDerivAt_iff_tendsto_slope.mp (hd' ξ z hz)

include hd in
theorem moving_derivative {z : ℂ} (hz : z ∈ right) {v : ℂ → H} {v' : H}
    (hv : HasDerivAt v v' z) :
    HasDerivAt (fun w => f.op hs w (v w)) (g.op hs z (v z) + f.op hs z v') z := by
  have h₀ := hasDerivAt_iff_tendsto_slope.mp (f.strong_derivative g hs hd hz (v z))
  have h₁ := ((f.strong_derivative g hs hd hz v').continuousAt).continuousWithinAt
    (s := {z}ᶜ)
  have h₂ : Tendsto (fun w => f.op hs w (_root_.slope v z w - v')) (𝓝[≠] z) (𝓝 0) := by
    obtain ⟨C,hC⟩ := f.uniform_bound hs hz
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivAt_iff_tendsto_slope.mp hv)).const_mul C
    rw [mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hC] with w hw using hw _
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have ht := h₀.add (h₂.add (show Tendsto _ _ _ from h₁))
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun w => ?_)
  simp only [slope_def_module,map_sub,map_smul,smul_sub]
  abel

end Field

end QM.WaveOperators.Dollard.Laplace
