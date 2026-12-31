module

public import QM.ProductFormula.Commutator
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Symmetric splitting with a nested commutator bound

Two outer steps for A of duration s/2 surround one full step for B.
The proof bounds the time derivative of an interpolating product. The
terms linear in the commutator cancel before any norms are taken.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Perturbation Filter MeasureTheory NormedSpace
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem quadratic_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → X) (C t : ℝ) (hf : ∀ s, ‖f s‖ ≤ C * (|s| ^ 2 / 2)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ C * (|t| ^ 3 / 6) := by
  rw [intervalIntegral.norm_intervalIntegral_eq]
  calc
    _ ≤ ∫ s in Set.uIoc 0 t, C * (|s| ^ 2 / 2) := MeasureTheory.norm_integral_le_of_norm_le
      ((show Continuous (fun s : ℝ => C * (|s| ^ 2 / 2)) by fun_prop).integrableOn_uIoc)
      (Eventually.of_forall hf)
    _ = _ := by
      have he : (∫ s in Set.uIoc 0 t, |s| ^ 2) = |t| ^ 3 / 3 := by
        simpa [show (2 : ℝ) + 1 = 3 by norm_num] using (integral_pow_abs_sub_uIoc (a := 0) (b := t) 2)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div, he]
      ring

private theorem cancellation (U V X Y : H →L[ℂ] H) (s : ℝ) :
    bracket U Y * V + U * bracket V X =
      (bracket U Y - s • (U * bracket X Y)) * V +
      U * (bracket V X - s • (bracket Y X * V)) := by
  rw [bracket_flip X Y, sub_mul, mul_sub, neg_mul, smul_neg, mul_neg, sub_neg_eq_add,
    smul_mul_assoc, mul_smul_comm, mul_assoc U (bracket X Y)]
  abel

variable [CompleteSpace H] (h : Hbar) (A B : H →L[ℂ] H)

private theorem combined_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (s : ℝ) :
    ‖bracket (evolve h A s) (generator h B) * evolve h B s +
      evolve h A s * bracket (evolve h B s) (generator h A)‖ ≤
    (‖bracket (generator h A) (bracket (generator h A) (generator h B))‖ +
     ‖bracket (generator h B) (bracket (generator h B) (generator h A))‖) * (|s| ^ 2 / 2) := by
  rw [cancellation _ _ _ _ s, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((right_contraction (norm_evolve_le_one h B hb _) _).trans
      (expand_left h A (generator h B) ha s))
    ((left_contraction (norm_evolve_le_one h A ha _) _).trans
      (expand_right h B (generator h A) hb s)))

omit [CompleteSpace H] in
private theorem nested_norm :
    ‖bracket (generator h A) (bracket (generator h A) (generator h B))‖ =
      ‖bracket A (bracket A B)‖ / h.val ^ 3 := by
  have he : bracket (generator h A) (bracket (generator h A) (generator h B)) =
      generator h (generator h (generator h (bracket A (bracket A B)))) := by
    simp only [bracket, generator, smul_mul_assoc, mul_smul_comm, smul_sub, sub_mul, mul_sub]
  rw [he, norm_generator, norm_generator, norm_generator]
  simp only [div_eq_mul_inv]
  ring

private theorem symmetric_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ) :
    ‖evolve h A t * evolve h B t * evolve h A t - evolve h (A+B+A) t‖ ≤
      (‖bracket A (bracket A B)‖ / h.val ^ 3 +
       ‖bracket B (bracket B A)‖ / h.val ^ 3) * (|t| ^ 3 / 6) := by
  let f := fun s => evolve h (A+B+A) (t-s) * evolve h A s * evolve h B s * evolve h A s
  let g := fun s => evolve h (A+B+A) (t-s) *
    (bracket (evolve h A s) (generator h B) * evolve h B s +
      evolve h A s * bracket (evolve h B s) (generator h A)) * evolve h A s
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    refine ((((backward_derivative h (A+B+A) t s).mul (forward_right h A s)).mul
      (evolve_derivative h B s)).mul (evolve_derivative h A s)).congr_deriv ?_
    have hs : generator h (A+B+A) = generator h A + generator h B + generator h A := by
      simp only [generator, smul_add]
    have hcomm : generator h A * evolve h A s = evolve h A s * generator h A :=
      (evolve_derivative h A s).unique (forward_right h A s)
    unfold g bracket
    rw [hs, mul_sub (evolve h A s) (evolve h B s * generator h A),
      ← mul_assoc (evolve h A s) (generator h A) (evolve h B s), ← hcomm]
    simp only [Pi.mul_apply]
    noncomm_ring
  have hc : Continuous g := by
    have hu := evolve_continuous h A
    have hv := evolve_continuous h B
    exact (((evolve_continuous h (A+B+A)).comp (continuous_const.sub continuous_id)).mul
      ((((hu.mul continuous_const).sub (continuous_const.mul hu)).mul hv).add
      (hu.mul ((hv.mul continuous_const).sub (continuous_const.mul hv))))).mul hu
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  simp only [f, sub_self, sub_zero, evolve_zero, one_mul, mul_one] at hi
  rw [← hi, ← nested_norm, ← nested_norm]
  apply quadratic_integral
  intro s
  exact (right_contraction (norm_evolve_le_one h A ha _) _).trans
    ((left_contraction (norm_evolve_le_one h _ ((ha.add hb).add ha) _) _).trans
      (combined_error h A B ha hb s))

/-- One symmetric step. The rightmost half-step acts first. -/
def strangStep (s : ℝ) : H →L[ℂ] H :=
  evolve h A (s/2) * evolve h B s * evolve h A (s/2)

theorem strang_contraction (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (s : ℝ) :
    ‖strangStep h A B s‖ ≤ 1 :=
  (right_contraction (norm_evolve_le_one h A ha _) _).trans
    ((left_contraction (norm_evolve_le_one h A ha _) _).trans (norm_evolve_le_one h B hb _))

omit [CompleteSpace H] in
private theorem half_brackets :
    ‖bracket ((2:ℝ)⁻¹ • A) (bracket ((2:ℝ)⁻¹ • A) B)‖ = ‖bracket A (bracket A B)‖ / 4 ∧
    ‖bracket B (bracket B ((2:ℝ)⁻¹ • A))‖ = ‖bracket B (bracket B A)‖ / 2 := by
  have hl (X Y : H →L[ℂ] H) : bracket ((2:ℝ)⁻¹ • X) Y = (2:ℝ)⁻¹ • bracket X Y := by
    rw [bracket, bracket, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hr (X Y : H →L[ℂ] H) : bracket X ((2:ℝ)⁻¹ • Y) = (2:ℝ)⁻¹ • bracket X Y := by
    rw [bracket, bracket, smul_mul_assoc, mul_smul_comm, smul_sub]
  simp only [hl, hr, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor <;> ring

/-- Cubic local error, including the asymmetry between the two terms. -/
theorem strang_step_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ) :
    ‖strangStep h A B t - evolve h (A+B) t‖ ≤
    (‖bracket A (bracket A B)‖ + 2 * ‖bracket B (bracket B A)‖) * |t| ^ 3 /
      (24 * h.val ^ 3) := by
  have hhalf : IsSelfAdjoint ((2:ℝ)⁻¹ • A) := IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ha
  have he := symmetric_error h _ B hhalf hb t
  have hsum : (2:ℝ)⁻¹ • A + B + (2:ℝ)⁻¹ • A = A + B := by
    rw [add_right_comm, ← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have htime : evolve h ((2:ℝ)⁻¹ • A) t = evolve h A (t/2) := by
    unfold evolve generator
    rw [smul_comm (-Complex.I / _), smul_smul, div_eq_mul_inv t]
  rw [hsum, htime, (half_brackets A B).1, (half_brackets A B).2] at he
  exact he.trans (le_of_eq (by ring))

/-- Operator norm error at any real time for a positive number of steps. -/
theorem strang_error (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    ‖strangStep h A B (t / n) ^ n - evolve h (A+B) t‖ ≤
    (‖bracket A (bracket A B)‖ + 2 * ‖bracket B (bracket B A)‖) * |t| ^ 3 /
      (24 * h.val ^ 3) / n ^ 2 := by
  have he := power_error (strang_contraction h A B ha hb (t/n))
    (norm_evolve_le_one h (A+B) (ha.add hb) (t/n)) n
  rw [evolve_power _ _ _ hn] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (strang_step_error h A B ha hb _)
    (Nat.cast_nonneg n)).trans (le_of_eq ?_))
  rw [abs_div, Nat.abs_cast]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hh := h.2
  field_simp

theorem strang (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ) :
    Tendsto (fun n : ℕ => strangStep h A B (t / n) ^ n) atTop (𝓝 (evolve h (A+B) t)) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (‖bracket A (bracket A B)‖ + 2 * ‖bracket B (bracket B A)‖) *
      |t| ^ 3 / (24 * h.val ^ 3))).div_atTop hpow) (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact strang_error h A B ha hb t hn

end QM.ProductFormula
