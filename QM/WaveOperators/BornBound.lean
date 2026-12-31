module

public import QM.WaveOperators.BornIterate
public import QM.WaveOperators.SmallPotential
import Mathlib.Tactic.Ring

/-!
# Geometric majorants for the Born expansion

Factor the potential as a product of two bounded `L²` multipliers.
Only the free evolution between consecutive factors enters the majorant.
The last propagator may be interacting. In particular, the same estimate
controls the truncated expansion and its exact remainder.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction) (D : Dynamics H)
variable (M N : Localizer) {a : ℝ}

/-- Factorization in the order in which the operators act. -/
def Product : Prop := ∀ u : H, L.action u = N.action (M.action u)

theorem product_of_ae
    (he : ∀ᵐ q ∂volume, L.potential.val q = N.potential.val q * M.potential.val q) :
    L.Product M N := by
  intro u
  apply Lp.ext
  filter_upwards [he, L.action_ae u, N.action_ae (M.action u), M.action_ae u]
    with q h₁ h₂ h₃ h₄
  rw [h₂, h₃, h₄, h₁, Complex.ofReal_mul, mul_assoc]

/-- Dimensionless ratio per unit coupling. -/
def ratio (a : ℝ) : ℝ := 1 / P.h.val * ∫ t in Ioi (0 : ℝ), M.kernel P N a t

theorem ratio_nonneg (ha : 0 < a) : 0 ≤ ratio P M N a :=
  mul_nonneg (one_div_pos.mpr P.h.2).le (integral_nonneg (M.kernel_nonneg P N ha))

theorem ratio_eq (ha : 0 < a) :
    ratio P M N a =
      (a * (M.bound * N.bound) + 2 * M.amplitude P N * a ^ (-(1 / 2 : ℝ))) / P.h.val := by
  rw [ratio, M.kernel_integral P N ha, div_mul_eq_mul_div, one_mul]

theorem iterate_bound (h : L.Product M N) (ha : 0 < a)
    (n : ℕ) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖L.iterate P d D n t (N.action x)‖ ≤ (ratio P M N a ^ n * N.bound) * ‖x‖ := by
  induction n generalizing x t with
  | zero =>
    rw [iterate, Dynamics.norm, pow_zero, one_mul]
    exact N.action_le _
  | succ n ih =>
    let r := ratio P M N a
    have hr : 0 ≤ r := ratio_nonneg P M N ha
    let C := r ^ n * N.bound
    have hc : 0 ≤ C := mul_nonneg (pow_nonneg hr _) N.nonneg
    have hi := ((M.kernel_integrable P N ha).const_mul ‖x‖).const_mul C
    have hle : ‖∫ s in Ioc 0 t, L.iterate P d D n (t - s) (L.backward P d s (N.action x))‖ ≤
        ∫ s in Ioi (0 : ℝ), C * (‖x‖ * M.kernel P N a s) := by
      refine (norm_integral_le_of_norm_le
        (IntegrableOn.mono_set hi (show Ioc 0 t ⊆ Ioi 0 from Ioc_subset_Ioi_self)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [backward, h]
        refine (ih _ (sub_nonneg.mpr hs.2)).trans (mul_le_mul_of_nonneg_left ?_ hc)
        simpa only [Direction.opposite_time] using
          M.kernel_bound P N ha d.opposite s hs.1.le x
      · exact setIntegral_mono_set hi (Eventually.of_forall fun s =>
          mul_nonneg hc (mul_nonneg (norm_nonneg _) (M.kernel_nonneg P N ha s)))
          (Eventually.of_forall fun _ he => Ioc_subset_Ioi_self he)
    rw [L.iterate_succ, norm_smul, coefficient_norm, intervalIntegral.integral_of_le ht]
    refine (mul_le_mul_of_nonneg_left hle (one_div_pos.mpr P.h.2).le).trans_eq ?_
    rw [integral_const_mul, integral_const_mul, pow_succ]
    unfold C r ratio
    ring

/-- The integrand of the coefficient at order `n+1`. -/
def waveIntegrand (n : ℕ) (x : H) (t : ℝ) : H :=
  L.iterate P d D n t (L.contact P d x t)

theorem waveIntegrand_continuous (n : ℕ) (x : H) :
    Continuous (L.waveIntegrand P d D n x) :=
  (L.iterate_continuous P d D n).comp (continuous_id.prodMk (L.contact_continuous P d x))

theorem waveIntegrand_bound (h : L.Product M N) (ha : 0 < a)
    (n : ℕ) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖L.waveIntegrand P d D n x t‖ ≤
      (ratio P M N a ^ n * N.bound) * ‖M.contact P d x t‖ := by
  rw [waveIntegrand, contact, h]
  exact L.iterate_bound P d D M N h ha n _ ht

theorem waveIntegrand_integrable (h : L.Product M N) (n : ℕ) {x : H} (hx : M.Probe P x) :
    IntegrableOn (L.waveIntegrand P d D n x) (Ioi 0) := by
  refine ((hx.finite d).const_mul (ratio P M N 1 ^ n * N.bound)).mono'
    (L.waveIntegrand_continuous P d D n x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact L.waveIntegrand_bound P d D M N h zero_lt_one n x (le_of_lt ht)

/-- The order `n+1` transition vector. -/
def waveCoefficient (n : ℕ) (x : H) : H :=
  coefficient P d • ∫ t in Ioi (0 : ℝ), L.waveIntegrand P d D n x t

theorem waveCoefficient_bound (h : L.Product M N) (ha : 0 < a)
    (n : ℕ) {x : H} (hx : M.Probe P x) :
    ‖L.waveCoefficient P d D n x‖ ≤ ratio P M N a ^ n * (N.bound * M.cost P d x) := by
  rw [waveCoefficient, norm_smul, coefficient_norm]
  have hi := (hx.finite d).const_mul (ratio P M N a ^ n * N.bound)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_)
    (one_div_pos.mpr P.h.2).le).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact L.waveIntegrand_bound P d D M N h ha n x (le_of_lt ht)
  · rw [integral_const_mul, cost]
    ring

end QM.WaveOperators.Localizer
