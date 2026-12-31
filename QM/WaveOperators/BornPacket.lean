module

public import QM.WaveOperators.SecondBorn
import Mathlib.Tactic.Ring

/-!
# Born series tests using the potential alone

For a bounded integrable potential choose the square-root factors.
The convergence test then agrees with the smallness condition for
asymptotic completeness. Every translated Gaussian satisfies the
remaining hypotheses, for any positive width parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Localizer

variable (L : Localizer) (P : Particle)
variable (hV : Integrable L.potential.val) {a c : ℝ}

/-- Nonnegative square-root factor. -/
def firstRoot (hV : Integrable L.potential.val) : Localizer :=
  rootFactor hV L.bounded (fun y => Real.sqrt |y|) (by fun_prop)
    (fun _ => abs_of_nonneg (Real.sqrt_nonneg _))

/-- The sign is carried by the last factor. -/
def lastRoot (hV : Integrable L.potential.val) : Localizer :=
  rootFactor hV L.bounded signedRoot signedRoot_measurable signedRoot_abs

theorem product_root : L.Product (L.firstRoot hV) (L.lastRoot hV) :=
  L.product_of_ae _ _ (Eventually.of_forall fun q => (signedRoot_mul (L.potential.val q)).symm)

/-- The dimensionless ratio for the square-root factorization. -/
def bornRatio (a : ℝ) : ℝ :=
  (a * L.bound + 2 * P.dispersionConst 3 * (∫ q, |L.potential.val q|) / Real.sqrt a) /
    P.h.val

theorem root_ratio (ha : 0 < a) :
    ratio P (L.firstRoot hV) (L.lastRoot hV) a = L.bornRatio P a := by
  have hf : ‖(L.firstRoot hV).potential.profile‖ ^ 2 = ∫ q, |L.potential.val q| :=
    rootFactor_sq _ _ _ _ _
  have hg : ‖(L.lastRoot hV).potential.profile‖ ^ 2 = ∫ q, |L.potential.val q| :=
    rootFactor_sq _ _ _ _ _
  have he : ‖(L.lastRoot hV).potential.profile‖ = ‖(L.firstRoot hV).potential.profile‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hg.trans hf.symm)
  have hC : (L.firstRoot hV).bound * (L.lastRoot hV).bound = L.bound :=
    Real.mul_self_sqrt L.nonneg
  rw [ratio_eq P _ _ ha, hC, amplitude, he, mul_assoc (P.dispersionConst 3),
    ← sq, hf, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, bornRatio]
  ring

theorem bornRatio_nonneg (a : ℝ) (ha : 0 < a) : 0 ≤ L.bornRatio P a := by
  have hf : 0 ≤ ∫ q, |L.potential.val q| := integral_nonneg fun _ => abs_nonneg _
  have hd := P.dispersionConst_pos 3
  have hb := L.nonneg
  have hh := P.h.2
  unfold bornRatio
  positivity

include hV in
/-- This same sufficient condition guarantees unitary scattering. -/
theorem couple_small (ha : 0 < a) (hc : |c| * L.bornRatio P a < 1) :
    P.Small (L.couple c) := by
  refine ⟨hV.const_mul c, |c| * L.bound, a, mul_nonneg (abs_nonneg _) L.nonneg, ?_, ha, ?_⟩
  · filter_upwards [L.bounded] with q hq
    rw [couple, abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  · have hi : (∫ q, |(L.couple c).val q|) = |c| * ∫ q, |L.potential.val q| := by
      simp only [couple, abs_mul, integral_const_mul]
    rw [hi]
    rw [bornRatio, ← mul_div_assoc, div_lt_iff₀ P.h.2, one_mul,
      P.dispersionConst_eq, Nat.cast_ofNat] at hc
    exact lt_of_eq_of_lt (by ring) hc

include hV in
/-- Norm convergence for each wave operator applied to a Gaussian. -/
theorem packet_wave_hasSum (d : Direction) {ρ : ℝ} (hρ : 0 < ρ) (p : Space 3)
    (ha : 0 < a) (hc : |c| * L.bornRatio P a < 1) :
    HasSum (fun i => (c : ℂ) ^ i • L.bornVector P d (Gaussian.packet hρ p) i)
      ((P.wave (L.couple c) d).W (Gaussian.packet hρ p)) := by
  rw [← L.root_ratio P hV ha] at hc
  exact L.wave_hasSum P d c (L.product_root hV) ha ((L.firstRoot hV).packet_probe P hρ p) hc

include hV in
/-- Convergent Gaussian-to-Gaussian scattering amplitude. -/
theorem packet_matrix_hasSum {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (p q : Space 3)
    (ha : 0 < a) (hc : |c| * L.bornRatio P a < 1) :
    HasSum (fun i => (c : ℂ) ^ i *
      L.matrixCoefficient P (Gaussian.packet hρ p) (Gaussian.packet hσ q) i)
      (L.matrixElement P c (Gaussian.packet hρ p) (Gaussian.packet hσ q)) := by
  rw [← L.root_ratio P hV ha] at hc
  exact L.matrix_hasSum P c (L.product_root hV) ha
    ((L.firstRoot hV).packet_probe P hρ p) ((L.firstRoot hV).packet_probe P hσ q) hc

end QM.WaveOperators.Localizer
