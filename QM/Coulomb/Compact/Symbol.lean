module

public import QM.Coulomb.Packets
public import Physlib.SpaceAndTime.Space.Integrals.NormPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Integrable factors in three space dimensions

The inverse of the shifted free kinetic symbol is square-integrable. In
position space the square of the Coulomb singularity is locally integrable.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Filter Constants
open scoped SchwartzMap FourierTransform InnerProductSpace Topology

variable (Q : SpaceDQuantumSystem 3)

def radialConst : ℝ := (2 * Q.m)⁻¹ * (2 * Real.pi * (ℏ : ℝ)) ^ 2

theorem radialConst_pos : 0 < radialConst Q :=
  mul_pos (inv_pos.mpr (mul_pos two_pos Q.hm))
    (pow_pos (mul_pos (mul_pos two_pos Real.pi_pos) ℏ_pos) 2)

theorem kinetic_radial (p : Space 3) : kineticValue Q p = radialConst Q * ‖p‖ ^ 2 := by
  unfold kineticValue momentumValue radialConst
  simp only [inner_basis, mul_pow, ← Finset.mul_sum, ← Space.norm_sq_eq, mul_assoc]

theorem symbol_nonneg (p : Space 3) : 0 ≤ kineticValue Q p := by
  rw [kinetic_radial]
  exact mul_nonneg (radialConst_pos Q).le (sq_nonneg _)

def inverseFactor (p : Space 3) : ℝ := (kineticValue Q p + 1)⁻¹

theorem inverseFactor_pos (p : Space 3) : 0 < inverseFactor Q p :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (symbol_nonneg Q p) zero_lt_one)

theorem inverseFactor_continuous : Continuous (inverseFactor Q) :=
  ((kineticValue_continuous Q).add continuous_const).inv₀
    (fun p => (add_pos_of_nonneg_of_pos (symbol_nonneg Q p) zero_lt_one).ne')

theorem pole_sq_integrable {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun p : Space 3 => (‖p‖ ^ 2)⁻¹) (Metric.ball 0 R) := by
  have h := (Space.integrableOn_norm_rpow_ball_iff (d := 3) hR (-2)).mpr (by norm_num)
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_two] using h

private theorem tail_integrable :
    IntegrableOn (fun p : Space 3 => (‖p‖ ^ 4)⁻¹) (Metric.ball 0 1)ᶜ := by
  have h := (Space.integrableOn_norm_rpow_ball_compl_iff (d := 3) zero_lt_one
    (-(↑(4 : ℕ) : ℝ))).mpr (by norm_num)
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] using h

/-- Decay as |p|⁻² is fast enough for a square-integrable kernel in three dimensions. -/
theorem inverseFactor_integrable :
    Integrable (fun p => inverseFactor Q p ^ 2) := by
  have hcont := (inverseFactor_continuous Q).pow 2
  have hball : IntegrableOn (fun p => inverseFactor Q p ^ 2) (Metric.ball 0 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have htail : IntegrableOn (fun p => inverseFactor Q p ^ 2) (Metric.ball 0 1)ᶜ := by
    have hb : Integrable (fun p : Space 3 => (‖p‖ ^ 4)⁻¹)
        (volume.restrict (Metric.ball 0 1)ᶜ) := tail_integrable
    refine (hb.const_mul ((radialConst Q)⁻¹ ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : Space 3)) (ε := 1)).compl]
      with p hp
    have hp' : 1 ≤ ‖p‖ := by simpa [Metric.mem_ball] using hp
    have hq : 0 < radialConst Q * ‖p‖ ^ 2 :=
      mul_pos (radialConst_pos Q) (pow_pos (zero_lt_one.trans_le hp') 2)
    have hi : inverseFactor Q p ≤ (radialConst Q * ‖p‖ ^ 2)⁻¹ := by
      rw [inverseFactor, kinetic_radial]
      exact inv_anti₀ hq (le_add_of_nonneg_right zero_le_one)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (inverseFactor_pos Q p).le hi 2).trans_eq ?_
    rw [mul_inv, mul_pow, inv_pow (‖p‖ ^ 2), ← pow_mul]
  simpa using hball.union htail

end QM.Coulomb.Compact

end
