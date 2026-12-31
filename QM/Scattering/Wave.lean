module

public import QM.Scattering.Matching
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Ring

/-!
# A globally C¹ stationary scattering wave

The two interfaces are treated by one-sided differentiation and continuity
of the two slopes. The second derivative equation is asserted on the open
regions. A constant-modulus outgoing wave cannot be a square-integrable state.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering

open Filter Set MeasureTheory QuantumMechanics QuantumMechanics.RectangularBarrier
open scoped Topology ENNReal

/-- Join two functions at a single interface. -/
def splice (a : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ a then f t else g t

private theorem splice_left {a x : ℝ} {f g : ℝ → ℂ} (h : x < a) :
    splice a f g =ᶠ[𝓝 x] f := by
  filter_upwards [Iio_mem_nhds h] with t ht
  exact ite_eq_left (le_of_lt ht)

private theorem splice_right {a x : ℝ} {f g : ℝ → ℂ} (h : a < x) :
    splice a f g =ᶠ[𝓝 x] g := by
  filter_upwards [Ioi_mem_nhds h] with t ht
  exact ite_eq_right (not_le_of_gt ht)

theorem continuous_splice {a : ℝ} {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : f a = g a) : Continuous (splice a f g) := by
  unfold splice
  refine Continuous.if_le hf hg continuous_id continuous_const ?_
  intro x he
  change x = a at he
  exact he.symm ▸ h

/-- Joining C¹ pieces requires both matching equations. -/
theorem hasDerivAt_splice {a : ℝ} {f g df dg : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (h : f a = g a) (hd : df a = dg a) (x : ℝ) :
    HasDerivAt (splice a f g) (splice a df dg x) x := by
  rcases lt_trichotomy x a with hx | hx | hx
  · rw [show splice a df dg x = df x from ite_eq_left hx.le]
    exact (hf x).congr_of_eventuallyEq (splice_left hx)
  · subst x
    have hl : HasDerivWithinAt (splice a f g) (df a) (Iic a) a := by
      refine (hf a).hasDerivWithinAt.congr_of_mem ?_ (mem_Iic.mpr le_rfl)
      exact fun t ht => ite_eq_left ht
    have hr : HasDerivWithinAt (splice a f g) (dg a) (Ici a) a := by
      refine (hg a).hasDerivWithinAt.congr_of_mem ?_ (mem_Ici.mpr le_rfl)
      intro t ht
      rcases (mem_Ici.mp ht).eq_or_lt with ht | ht
      · subst t
        simpa [splice] using h
      · exact ite_eq_right (not_le_of_gt ht)
    rw [← hd] at hr
    have hboth := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hboth
    rw [show splice a df dg a = df a from ite_eq_left le_rfl]
    exact hboth
  · rw [show splice a df dg x = dg x from ite_eq_right (not_le_of_gt hx)]
    exact (hg x).congr_of_eventuallyEq (splice_right hx)

namespace Problem

variable (P : Problem)

/-- Scattering state normalized at the outgoing interface. -/
def wave : ℝ → ℂ :=
  splice P.Q.lower P.left (splice P.Q.upper P.middle P.right)

def slope : ℝ → ℂ :=
  splice P.Q.lower P.leftSlope (splice P.Q.upper P.middleSlope P.rightSlope)

theorem hasDerivAt_wave (x : ℝ) : HasDerivAt P.wave (P.slope x) x := by
  refine hasDerivAt_splice P.hasDerivAt_left
    (hasDerivAt_splice P.hasDerivAt_middle P.hasDerivAt_right
      P.match_upper P.match_upper_slope) ?_ ?_ x
  · simpa [splice, P.Q.h_bounds.le] using P.match_lower
  · simpa [splice, P.Q.h_bounds.le] using P.match_lower_slope

theorem deriv_wave : deriv P.wave = P.slope :=
  funext fun x => (P.hasDerivAt_wave x).deriv

theorem wave_contDiff : ContDiff ℝ 1 P.wave := by
  rw [contDiff_one_iff_deriv, P.deriv_wave]
  refine ⟨fun x => (P.hasDerivAt_wave x).differentiableAt, ?_⟩
  have hl : Continuous P.leftSlope := continuous_iff_continuousAt.mpr fun x =>
    (P.left_equation x).continuousAt
  have hm : Continuous P.middleSlope := continuous_iff_continuousAt.mpr fun x =>
    (P.middle_equation x).continuousAt
  have hr : Continuous P.rightSlope := continuous_iff_continuousAt.mpr fun x =>
    (P.right_equation x).continuousAt
  exact continuous_splice hl (continuous_splice hm hr P.match_upper_slope)
    (by simpa [splice, P.Q.h_bounds.le] using P.match_lower_slope)

theorem wave_left {x : ℝ} (h : x < P.Q.lower) : P.wave x = P.left x :=
  ite_eq_left h.le

theorem wave_middle {x : ℝ} (h : P.Q.lower < x) (h' : x < P.Q.upper) :
    P.wave x = P.middle x := by
  simp [wave, splice, h.not_ge, h'.le]

theorem wave_right {x : ℝ} (h : P.Q.upper < x) : P.wave x = P.right x := by
  simp [wave, splice, h.not_ge, (P.Q.h_bounds.trans h).not_ge]

private theorem potential_eq (x : ℝ) :
    P.Q.potentialFunction ⟨fun _ => x⟩ =
      if x ∈ Icc P.Q.lower P.Q.upper then P.Q.V₀ else 0 := by
  change (Icc P.Q.lower P.Q.upper).indicator (fun _ => P.Q.V₀) x = _
  by_cases h : x ∈ Icc P.Q.lower P.Q.upper <;> simp [h]

/-- The time-independent Schrödinger equation in every open region for arbitrary ℏ>0. -/
theorem wave_equation (x : ℝ) (hl : x ≠ P.Q.lower) (hu : x ≠ P.Q.upper) :
    HasDerivAt (deriv P.wave)
      ((2 * P.Q.m * (P.Q.potentialFunction ⟨fun _ => x⟩ - P.E) / P.hbar ^ 2) • P.wave x) x := by
  rw [P.deriv_wave, P.potential_eq]
  have hfree : 2 * P.Q.m * (0 - P.E) / P.hbar ^ 2 = -(P.k ^ 2) := by
    rw [P.k_sq]
    ring
  rcases lt_or_gt_of_ne hl with hx | hx
  · have ho : x ∉ Icc P.Q.lower P.Q.upper := fun h => hx.not_ge h.1
    rw [ite_eq_right ho, hfree, P.wave_left hx]
    exact (P.left_equation x).congr_of_eventuallyEq (splice_left hx)
  rcases lt_or_gt_of_ne hu with hy | hy
  · rw [ite_eq_left (mem_Icc.mpr ⟨hx.le, hy.le⟩), P.wave_middle hx hy]
    refine (P.middle_equation x).congr_of_eventuallyEq ?_
    have he : P.slope =ᶠ[𝓝 x] splice P.Q.upper P.middleSlope P.rightSlope := splice_right hx
    exact he.trans (splice_left hy)
  · have ho : x ∉ Icc P.Q.lower P.Q.upper := fun h => hy.not_ge h.2
    rw [ite_eq_right ho, hfree, P.wave_right hy]
    refine (P.right_equation x).congr_of_eventuallyEq ?_
    have he : P.slope =ᶠ[𝓝 x] splice P.Q.upper P.middleSlope P.rightSlope := splice_right hx
    exact he.trans (splice_right hy)

/-- Bridge to Physlib's definition, which fixes the numerical value of ℏ. -/
theorem stationary (hh : P.hbar = (Constants.ℏ : ℝ)) : P.Q.IsStationaryWave P.E P.wave := by
  refine ⟨P.wave_contDiff, ?_⟩
  intro x hl hu
  rw [← hh]
  exact P.wave_equation x hl hu

theorem current_conserved (hh : P.hbar = (Constants.ℏ : ℝ)) (x y : ℝ) :
    P.Q.probabilityCurrent P.wave x = P.Q.probabilityCurrent P.wave y :=
  probabilityCurrent_eq (P.stationary hh) x y

/-- Restate the exterior phases in the origin convention of Physlib. -/
theorem exterior_left :
    EqOn P.wave (fun x => (P.incident * ray P.k P.Q.lower 0) * planeWave P.k x +
      (P.reflected * ray (-P.k) P.Q.lower 0) * planeWave (-P.k) x) (Iio P.Q.lower) := by
  intro x hx
  rw [P.wave_left hx, left, ray_eq P.k P.Q.lower x, ray_eq (-P.k) P.Q.lower x]
  ring

theorem exterior_right :
    EqOn P.wave (fun x => ray P.k P.Q.upper 0 * planeWave P.k x) (Ioi P.Q.upper) := by
  intro x hx
  rw [P.wave_right hx, right]
  exact ray_eq _ _ _

/-- The flux identity also follows directly from the conserved Physlib current. -/
theorem incident_balance_from_current (hh : P.hbar = (Constants.ℏ : ℝ)) :
    ‖P.incident‖ ^ 2 = ‖P.reflected‖ ^ 2 + 1 := by
  simpa [norm_mul] using incident_norm_sq_eq (P.stationary hh) P.k_pos
    P.exterior_left P.exterior_right

/-- The outgoing half-line has constant modulus one and infinite measure. -/
theorem wave_not_memLp {p : ℝ≥0∞} (hp : p ≠ ∞) : ¬ MemLp P.wave p volume := by
  intro h
  have he : (fun x => ‖P.wave x‖) =ᵐ[volume.restrict (Ioi P.Q.upper)]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [P.wave_right hx, right, norm_ray]
  have hm := (memLp_congr_ae he).mp (h.norm.mono_measure Measure.restrict_le_self)
  have hf := (memLp_const_iff hp).mp hm
  simp [Measure.restrict_apply, Real.volume_Ioi] at hf

theorem wave_not_square_integrable : ¬ MemLp P.wave 2 volume :=
  P.wave_not_memLp (by simp)

end Problem
end QM.Scattering
end
