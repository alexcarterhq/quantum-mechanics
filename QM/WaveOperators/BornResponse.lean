module

public import QM.WaveOperators.BornStrong
import Mathlib.Tactic.Ring

/-!
# First-order response of finite-time trajectories

The comparison trajectory carries a first-order correction uniformly
bounded on the entire directed half-line by the free contact integral.
This permits another expansion of matrix elements for bounded `L²`
potentials, even when no factorized series bound is available.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction) (c : ℝ)
variable {x y : H}
local notation "U" => P.interacting (L.couple c)
local notation "U₀" => P.reference 3

theorem opposite_coefficient : coefficient P d.opposite = -coefficient P d := by
  rw [coefficient, coefficient, Direction.opposite_time, Complex.ofReal_neg, neg_mul]

theorem coefficient_conj : conj (coefficient P d) = -coefficient P d := by
  rw [coefficient, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, neg_div, mul_neg]

theorem coefficient_sq : coefficient P d ^ 2 = -1 / (P.h.val : ℂ) ^ 2 := by
  cases d <;> simp [coefficient, Direction.time, div_pow, Complex.I_sq]

/-- The forward trajectory correction on the directed time ray. -/
def orbitResponse (D : Dynamics H) (x : H) (t : ℝ) : H :=
  L.iterate P d.opposite D 1 t x

theorem orbitResponse_eq (x : H) (t : ℝ) :
    (U).U (d.time t) x = (U₀).U (d.time t) x + (c : ℂ) • L.orbitResponse P d U x t := by
  simpa only [Direction.opposite_time, neg_neg, orbitResponse] using
    L.duhamel_all P d.opposite c t x

theorem orbitResponse_continuous (D : Dynamics H) (x : H) :
    Continuous (L.orbitResponse P d D x) :=
  (L.iterate_continuous P d.opposite D 1).comp (continuous_id.prodMk continuous_const)

theorem orbitResponse_integral (D : Dynamics H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    L.orbitResponse P d D x t = -coefficient P d •
      ∫ r in Ioc 0 t, D.U (d.time (t-r)) (L.contact P d x r) := by
  rw [orbitResponse, iterate, intervalIntegral.integral_of_le ht]
  simp only [iterate, backward, Direction.opposite_time, neg_neg, opposite_coefficient, contact]

theorem orbitResponse_bound (D : Dynamics H) (hx : L.Probe P x) {t : ℝ} (ht : 0 ≤ t) :
    ‖L.orbitResponse P d D x t‖ ≤ L.cost P d x := by
  rw [orbitResponse]
  refine (L.iterate_one_bound P d.opposite D x ht).trans ?_
  simp only [backward, Direction.opposite_time, neg_neg, cost]
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr P.h.2).le
  exact setIntegral_mono_set (hx.finite d) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ he => Ioc_subset_Ioi_self he)

theorem orbitResponse_limit (x : H) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun z => L.orbitResponse P d (P.interacting (L.couple z)) x t)
      (𝓝 0) (𝓝 (L.orbitResponse P d U₀ x t)) := by
  simp only [L.orbitResponse_integral P d _ x ht]
  apply Tendsto.const_smul
  have hcont := L.contact_continuous P d x
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖L.contact P d x s‖)
    (Eventually.of_forall fun z => ((P.interacting (L.couple z)).action_continuous
      (d.continuous.comp (continuous_const.sub continuous_id)) hcont).aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun s => (Dynamics.norm _ _ _).le)
    (hcont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simpa only [Direction.opposite_time, neg_neg] using
    L.backward_limit P d.opposite (L.contact P d x s) (sub_nonneg.mpr hs.2)

/-- Chronologically ordered interaction-picture scalar integrand. -/
def twoContact (x y : H) (t r : ℝ) : ℂ :=
  ⟪L.interaction P (d.time r) x, L.interaction P (d.time t) y⟫_ℂ

theorem orbitResponse_inner (x y : H) {t : ℝ} (ht : 0 ≤ t) :
    ⟪L.orbitResponse P d U₀ x t, L.contact P d y t⟫_ℂ =
      coefficient P d * ∫ r in Ioc 0 t, L.twoContact P d x y t r := by
  have hi : IntegrableOn (fun r => (U₀).U (d.time (t-r)) (L.contact P d x r)) (Ioc 0 t) :=
    ((U₀).action_continuous (d.continuous.comp (continuous_const.sub continuous_id))
      (L.contact_continuous P d x)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [L.orbitResponse_integral P d _ x ht, inner_smul_left, map_neg, coefficient_conj, neg_neg,
    ← inner_conj_symm, ← integral_inner hi, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  rw [inner_conj_symm, ← (U₀).inner (-(d.time t)), Dynamics.compose,
    show -(d.time t) + d.time (t-r) = -(d.time r) by
      cases d <;> simp only [Direction.time] <;> ring]
  rfl

/-- Matrix element on one directed half-line. -/
def pairedResponse (D : Dynamics H) (x y : H) (t : ℝ) : ℂ :=
  ⟪L.orbitResponse P d D x t, L.contact P d y t⟫_ℂ

theorem pairedResponse_continuous (D : Dynamics H) (x y : H) :
    Continuous (L.pairedResponse P d D x y) :=
  (L.orbitResponse_continuous P d D x).inner (L.contact_continuous P d y)

theorem pairedResponse_bound (D : Dynamics H) (hx : L.Probe P x) (y : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖L.pairedResponse P d D x y t‖ ≤ L.cost P d x * ‖L.contact P d y t‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (L.orbitResponse_bound P d D hx ht) (norm_nonneg _))

theorem pairedResponse_integrable (D : Dynamics H) (hx : L.Probe P x) (hy : L.Probe P y) :
    IntegrableOn (L.pairedResponse P d D x y) (Ioi 0) := by
  refine ((hy.finite d).const_mul (L.cost P d x)).mono'
    (L.pairedResponse_continuous P d D x y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact L.pairedResponse_bound P d D hx y (le_of_lt ht)

end QM.WaveOperators.Localizer
