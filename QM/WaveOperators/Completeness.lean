module

public import QM.WaveOperators.Localized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete wave operators for a small factored interaction

Split the propagation time at `a > 0`. On `[0,a]` use the norm bound
for both multipliers. On `(a,∞)` use the dispersive estimate. If the
sum of the two kernel masses is below `ℏ`, the reversed wave operators
exist and the original isometries are surjective.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace Real

namespace QM.WaveOperators.Localizer

variable (L : Localizer) (P : Particle) (R : Localizer) {a : ℝ}

/-- Upper bound on the localized free evolution, with split time `a`. -/
def kernel (a t : ℝ) : ℝ :=
  if t ≤ a then L.bound * R.bound else L.amplitude P R * t ^ (-(3 / 2 : ℝ))

theorem kernel_nonneg (ha : 0 < a) (t : ℝ) : 0 ≤ L.kernel P R a t := by
  unfold kernel
  split_ifs with h
  · exact mul_nonneg L.nonneg R.nonneg
  · exact mul_nonneg (L.amplitude_nonneg P R)
      (Real.rpow_nonneg (ha.trans (lt_of_not_ge h)).le _)

theorem kernel_bound (ha : 0 < a) (d : Direction) (t : ℝ) (ht : 0 ≤ t)
    (y : SpaceDHilbertSpace 3) :
    ‖L.action ((P.reference 3).U (d.time t) (R.action y))‖ ≤ ‖y‖ * L.kernel P R a t := by
  unfold kernel
  split_ifs with h
  · exact L.localized_short P R _ _
  · have h₁ := L.localized_long P R (d.time_ne (ha.trans (lt_of_not_ge h))) y
    rw [d.abs_time, abs_of_nonneg ht] at h₁
    exact h₁

private theorem kernel_left (a : ℝ) :
    EqOn (L.kernel P R a) (fun _ => L.bound * R.bound) (Ioc 0 a) :=
  fun _ ht => ite_eq_left ht.2

private theorem kernel_right (a : ℝ) :
    EqOn (L.kernel P R a) (fun t => L.amplitude P R * t ^ (-(3 / 2 : ℝ))) (Ioi a) :=
  fun _ ht => ite_eq_right (not_le.mpr ht)

theorem kernel_integrable (ha : 0 < a) : IntegrableOn (L.kernel P R a) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun _ : ℝ => L.bound * R.bound) (Ioc 0 a) :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hi.congr_fun (L.kernel_left P R a).symm measurableSet_Ioc
  · exact IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) ha).const_mul
      (L.amplitude P R)) (L.kernel_right P R a).symm measurableSet_Ioi

/-- Exact integral of the two-piece upper bound. -/
theorem kernel_integral (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), L.kernel P R a t) =
      a * (L.bound * R.bound) + 2 * L.amplitude P R * a ^ (-(1 / 2 : ℝ)) := by
  have hi := L.kernel_integrable P R ha
  have hd : Disjoint (Ioc 0 a) (Ioi a) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union hd measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi ha.le)),
    setIntegral_congr_fun measurableSet_Ioc (L.kernel_left P R a),
    setIntegral_congr_fun measurableSet_Ioi (L.kernel_right P R a),
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left ha.le, smul_eq_mul,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
  ring

variable (V : Potential) (d : Direction)

theorem factored (he : ∀ᵐ q ∂volume, V.val q = R.potential.val q * L.potential.val q) :
    Factored (P.total V) (P.free 3) L.action R.action := by
  refine ⟨P.total_domain V, fun x hx hy => ?_⟩
  change P.free 3 ⟨x, hy⟩ + V.op ⟨x, hx.2⟩ - P.free 3 ⟨x, hy⟩ = _
  rw [add_sub_cancel_left]
  apply Lp.ext
  filter_upwards [multiplier_apply (g := V.val) ⟨x, hx.2⟩,
    R.action_ae (L.action x), L.action_ae x, he] with q h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, Complex.ofReal_mul, mul_assoc]

open Gaussian

theorem reverse_exists (he : ∀ᵐ q ∂volume, V.val q = R.potential.val q * L.potential.val q)
    (ha : 0 < a)
    (hs : a * (L.bound * R.bound) + 2 * L.amplitude P R * a ^ (-(1 / 2 : ℝ)) < P.h.val) :
    Nonempty (WaveOperator (P.reference 3) (P.interacting V) d) := by
  rw [← L.kernel_integral P R ha] at hs
  refine (L.factored P R V he).reverse_cook P.h (P.total_selfAdjoint V)
    (P.free_selfAdjoint 3) d (L.kernel_integrable P R ha) (L.kernel_bound P R ha d)
    (L.kernel_nonneg P R ha) hs _ (packet_span pi_pos 3) ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨packet_mem_free _ P p, L.localized_packet P d _ p⟩

/-- Under a quantitative smallness condition the wave operator covers
the whole interacting Hilbert space in either time direction. -/
theorem complete (he : ∀ᵐ q ∂volume, V.val q = R.potential.val q * L.potential.val q)
    (ha : 0 < a)
    (hs : a * (L.bound * R.bound) + 2 * L.amplitude P R * a ^ (-(1 / 2 : ℝ)) < P.h.val) :
    Function.Surjective (P.wave V d).W :=
  (P.wave V d).surjective_iff_reverse.mpr (L.reverse_exists P R V d he ha hs)

end QM.WaveOperators.Localizer
