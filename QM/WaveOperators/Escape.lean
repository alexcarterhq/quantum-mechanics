module

public import QM.WaveOperators.Detection
public import QM.WaveOperators.ShortRange
import Mathlib.Tactic.Linarith

/-!
# Escape of position probability

A moving detector whose volume is `o(t³)` sees probability tending to
zero in every three-dimensional scattering state in the corresponding
time direction. No averaging over time, regularity of the detector motion
or finiteness of a state moment is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics
open scoped Topology ENNReal

namespace QM.WaveOperators

section Dense

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (F : ℝ → H →L[ℂ] E)

private def vanishing : Submodule ℂ H where
  carrier := {x | Tendsto (fun t => F t x) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun t => F t x) atTop (𝓝 0) at hx
    change Tendsto (fun t => F t y) atTop (𝓝 0) at hy
    change Tendsto (fun t => F t (x + y)) atTop (𝓝 0)
    simpa only [map_add, add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto (fun t => F t x) atTop (𝓝 0) at hx
    change Tendsto (fun t => F t (c • x)) atTop (𝓝 0)
    simpa only [map_smul, smul_zero] using hx.const_smul c

/-- Strong convergence to zero for a family of contractions can be
tested on any family with dense linear span. -/
theorem tendsto_zero_of_dense (hb : ∀ t x, ‖F t x‖ ≤ ‖x‖)
    (S : Set H) (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hs : ∀ x ∈ S, Tendsto (fun t => F t x) atTop (𝓝 0)) (x : H) :
    Tendsto (fun t => F t x) atTop (𝓝 0) := by
  have hi : Submodule.span ℂ S ≤ vanishing F := Submodule.span_le.mpr hs
  have hx : x ∈ closure (Submodule.span ℂ S : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hdense]
    trivial
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  have hv : Tendsto (fun t => F t y) atTop (𝓝 0) := hi hy
  filter_upwards [Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε)] with t ht
  refine lt_of_le_of_lt (dist_triangle _ (F t y) _) ?_
  have hle : dist (F t x) (F t y) ≤ dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact hb _ _
  linarith

end Dense

/-- A measurable window at each time, with no time regularity assumption.
The volume is finite at each time and subcritical for ballistic expansion. -/
structure Window (n : ℕ) where
  region : ℝ → Set (Space n)
  measurable : ∀ t, MeasurableSet (region t)
  finite : ∀ t, volume (region t) ≠ ∞
  small : Tendsto (fun t => volume.real (region t) / t ^ n) atTop (𝓝 0)

namespace Window

/-- A fixed detector of finite volume in any positive dimension. -/
def fixed {n : ℕ} (hn : 0 < n) {s : Set (Space n)} (hs : MeasurableSet s)
    (hf : volume s ≠ ∞) : Window n where
  region _ := s
  measurable _ := hs
  finite _ := hf
  small := tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn.ne')

end Window

namespace Particle

open Gaussian

variable (P : Particle) (d : Direction) {n : ℕ}

theorem packet_window_bound (w : Window n) {ρ : ℝ} (hρ : 0 < ρ) (p : Space n)
    {t : ℝ} (ht : 0 < t) :
    (density ((P.reference n).U (d.time t) (packet hρ p))).real (w.region t) ≤
      P.dispersionConst n ^ 2 * (volume.real (w.region t) / t ^ n) := by
  have hs : d.time t ≠ 0 := abs_pos.mp (by rw [d.abs_time]; exact abs_pos.mpr ht.ne')
  have hd := P.dispersion hρ p (d.time t) hs
  rw [d.abs_time, abs_of_pos ht] at hd
  refine (density_le (w.measurable t) (w.finite t) _ hd).trans_eq ?_
  have he : (t ^ (-((n : ℝ) / 2))) ^ 2 = (t ^ n)⁻¹ := by
    rw [sq, ← Real.rpow_add ht, show -((n : ℝ) / 2) + -((n : ℝ) / 2) = -(n : ℝ) by ring,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [mul_pow, he, div_eq_mul_inv, mul_left_comm]

theorem free_window_norm (w : Window n) (x : SpaceDHilbertSpace n) :
    Tendsto (fun t => detector (w.measurable t) ((P.reference n).U (d.time t) x))
      atTop (𝓝 0) := by
  let F := fun t => (detector (w.measurable t)).comp ((P.reference n).U (d.time t))
  have hc (t : ℝ) (v : SpaceDHilbertSpace n) : ‖F t v‖ ≤ ‖v‖ :=
    (detector_le (w.measurable t) _).trans_eq ((P.reference n).norm _ v)
  apply tendsto_zero_of_dense F hc _ (packet_span (half_pos Real.pi_pos) n)
  rintro _ ⟨p, rfl⟩
  let u := packet (half_pos Real.pi_pos) p
  have hs : Tendsto (fun t => ‖F t u‖ ^ 2) atTop (𝓝 0) := by
    have ht := w.small.const_mul (P.dispersionConst n ^ 2)
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
    change ‖detector (w.measurable t) ((P.reference n).U (d.time t) u)‖ ^ 2 ≤ _
    rw [detector_weight]
    exact P.packet_window_bound d w _ p ht'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- Position probability vanishes in any subcritical moving detector,
for every free state. -/
theorem free_escape (w : Window n) (x : SpaceDHilbertSpace n) :
    Tendsto (fun t => (density ((P.reference n).U (d.time t) x)).real (w.region t))
      atTop (𝓝 0) := by
  simpa only [detector_weight, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
    (P.free_window_norm d w x).norm.pow 2

/-- Free asymptotics imply genuine escape of position probability even
for a moving family of subcritical windows. -/
theorem wave_escape (V : Potential) (w : Window 3) (x : SpaceDHilbertSpace 3) :
    Tendsto (fun t => (density ((P.interacting V).U (d.time t)
      ((P.wave V d).W x))).real (w.region t)) atTop (𝓝 0) := by
  let Y := fun t => (P.interacting V).U (d.time t) ((P.wave V d).W x)
  let X := fun t => (P.reference 3).U (d.time t) x
  have he : Tendsto (fun t => detector (w.measurable t) (Y t)) atTop (𝓝 0) := by
    apply (P.free_window_norm d w x).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (P.wave_asymptotic V d x)
    refine Eventually.of_forall fun t => ?_
    change dist (detector (w.measurable t) (X t)) (detector (w.measurable t) (Y t)) ≤
      ‖Y t - X t‖
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact detector_le _ _
  simpa only [detector_weight, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
    he.norm.pow 2

theorem escape_in_range (V : Potential) (w : Window 3) {y : SpaceDHilbertSpace 3}
    (hy : y ∈ (P.wave V d).range) :
    Tendsto (fun t => (density ((P.interacting V).U (d.time t) y)).real (w.region t))
      atTop (𝓝 0) := by
  obtain ⟨x, rfl⟩ := ((P.wave V d).mem_range _).mp hy
  exact P.wave_escape d V w x

theorem local_decay (V : Potential) {s : Set (Space 3)} (hs : MeasurableSet s)
    (hf : volume s ≠ ∞) {y : SpaceDHilbertSpace 3} (hy : y ∈ (P.wave V d).range) :
    Tendsto (fun t => (density ((P.interacting V).U (d.time t) y)).real s)
      atTop (𝓝 0) :=
  P.escape_in_range d V (Window.fixed (by decide) hs hf) hy

end Particle
end QM.WaveOperators
