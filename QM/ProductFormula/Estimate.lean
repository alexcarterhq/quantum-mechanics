module

public import QM.Perturbation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Operator estimates for repeated short experiments

The telescoping estimate works for contractions without commutativity. It converts
a quadratic one-step error into a bound inversely proportional to the number
of steps. The second estimate controls commutators with unitary evolution.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Perturbation NormedSpace Filter MeasureTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H

theorem left_contraction {A : Op} (ha : ‖A‖ ≤ 1) (B : Op) : ‖A * B‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem right_contraction {B : Op} (hb : ‖B‖ ≤ 1) (A : Op) : ‖A * B‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem contraction_pow {A : Op} (ha : ‖A‖ ≤ 1) (n : ℕ) : ‖A ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (1 : Op).opNorm_le_bound zero_le_one fun x => by simp
  | succ n ih =>
    rw [pow_succ]
    exact (right_contraction ha _).trans ih

/-- A telescoping bound for arbitrary, possibly noncommuting contractions. -/
theorem power_error {A B : Op} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (n : ℕ) :
    ‖A ^ n - B ^ n‖ ≤ n * ‖A - B‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : A ^ (n+1) - B ^ (n+1) = A ^ n * (A - B) + (A ^ n - B ^ n) * B := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [he, Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℝ) * _)]
    exact (norm_add_le _ _).trans (add_le_add (left_contraction (contraction_pow ha n) _)
      ((right_contraction hb _).trans ih))

/-- Accumulation of a quadratic one-step error. -/
theorem subdivision_error (F G : ℝ → Op) (hf : ∀ s, ‖F s‖ ≤ 1) (hg : ∀ s, ‖G s‖ ≤ 1)
    {C : ℝ} (herr : ∀ s, ‖F s - G s‖ ≤ C * (|s| ^ 2 / 2)) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖F (t / n) ^ n - G (t / n) ^ n‖ ≤ C * (t ^ 2 / 2) / n := by
  refine (power_error (hf _) (hg _) n).trans
    ((mul_le_mul_of_nonneg_left (herr _) (Nat.cast_nonneg _)).trans (le_of_eq ?_))
  rw [sq_abs]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem limit_of_error {F : ℕ → Op} {B : Op} {C : ℝ}
    (herr : ∀ n : ℕ, 0 < n → ‖F n - B‖ ≤ C / n) : Tendsto F atTop (𝓝 B) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
      (.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact herr n hn

variable [CompleteSpace H] (h : Hbar) (A B : H →L[ℂ] H)

/-- Subdividing a single time-independent evolution is exact. -/
theorem evolve_power (t : ℝ) {n : ℕ} (hn : 0 < n) :
    evolve h A (t / n) ^ n = evolve h A t := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  unfold evolve
  rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')]

theorem evolve_derivative (s : ℝ) :
    HasDerivAt (evolve h A) (generator h A * evolve h A s) s :=
  hasDerivAt_exp_smul_const' (generator h A) s

theorem backward_derivative (t s : ℝ) :
    HasDerivAt (fun r => evolve h A (t-r)) (-(evolve h A (t-s) * generator h A)) s :=
  (hasDerivAt_exp_smul_const (generator h A) (t-s)).comp_const_sub t s

/-- A bounded observable B need not be self-adjoint in this estimate. -/
theorem commutator_bound (ha : IsSelfAdjoint A) (t : ℝ) :
    ‖evolve h A t * B - B * evolve h A t‖ ≤ ‖generator h A * B - B * generator h A‖ * |t| := by
  let C := B * generator h A - generator h A * B
  let g := fun s => evolve h A (t-s) * C * evolve h A s
  have hd (s : ℝ) : HasDerivAt (fun r => evolve h A (t-r) * B * evolve h A r) (g s) s := by
    refine (((backward_derivative h A t s).mul_const B).mul (evolve_derivative h A s)).congr_deriv ?_
    unfold g C
    noncomm_ring
  have hc : Continuous g :=
    (((evolve_continuous h A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (evolve_continuous h A)
  have hi : B * evolve h A t - evolve h A t * B = ∫ s in (0 : ℝ)..t, g s := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable 0 t)).symm
  have bound (s : ℝ) : ‖g s‖ ≤ ‖C‖ :=
    (right_contraction (norm_evolve_le_one h A ha _) _).trans
      (left_contraction (norm_evolve_le_one h A ha _) _)
  rw [norm_sub_rev, hi, norm_sub_rev (generator h A * B)]
  simpa only [sub_zero] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := g) (fun s _ => bound s)

omit [CompleteSpace H] in
theorem commutator_generator :
    generator h A * B - B * generator h A = generator h (A * B - B * A) := by
  simp only [generator, smul_mul_assoc, mul_smul_comm, smul_sub]

end QM.ProductFormula
