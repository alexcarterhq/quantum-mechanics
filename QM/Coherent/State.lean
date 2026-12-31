module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A coherent state on the full number basis

The state is an element of complex ℓ². The coefficient sums are unconditional
HasSum statements, including the vacuum at α = 0.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp ENNReal ComplexConjugate InnerProductSpace

abbrev Space := ℓ²(ℕ, ℂ)

theorem mem_two_iff (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable (fun n => ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  simp only [Real.rpow_two]

theorem norm_sq_hasSum (v : Space) :
    HasSum (fun n => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  simp only [Real.rpow_two] at h
  rw [h]
  exact ((mem_two_iff _).mp v.memℓp).hasSum

/-- Mean occupation number of a coherent state with complex label α. -/
def intensity (α : ℂ) : ℝ := ‖α‖ ^ 2

def amplitude (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-intensity α / 2) : ℂ) * (α ^ n / (Real.sqrt n.factorial : ℂ))

def poisson (α : ℂ) (n : ℕ) : ℝ :=
  Real.exp (-intensity α) * (intensity α ^ n / n.factorial)

theorem amplitude_sq (α : ℂ) (n : ℕ) : ‖amplitude α n‖ ^ 2 = poisson α n := by
  rw [amplitude, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, div_pow, sq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _), sq (Real.exp _), ← Real.exp_add,
    add_halves, poisson]
  rw [← pow_mul, Nat.mul_comm, pow_mul, intensity]

theorem poisson_nonneg (α : ℂ) (n : ℕ) : 0 ≤ poisson α n := by
  rw [← amplitude_sq]
  exact sq_nonneg _

/-- Normalization by the full exponential series. -/
theorem poisson_hasSum (α : ℂ) : HasSum (poisson α) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (intensity α)).mul_left
    (Real.exp (-intensity α))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

theorem amplitude_mem (α : ℂ) : Memℓp (amplitude α) 2 := by
  rw [mem_two_iff]
  simp_rw [amplitude_sq]
  exact (poisson_hasSum α).summable

/-- The infinite coherent superposition in the number representation. -/
def state (α : ℂ) : Space := ⟨amplitude α, amplitude_mem α⟩

theorem state_apply (α : ℂ) (n : ℕ) : state α n = amplitude α n := rfl

theorem poisson_weight (α : ℂ) (n : ℕ) : ‖state α n‖ ^ 2 = poisson α n :=
  amplitude_sq α n

@[simp] theorem norm_state (α : ℂ) : ‖state α‖ = 1 := by
  have h := norm_sq_hasSum (state α)
  simp_rw [poisson_weight] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact h.unique (poisson_hasSum α)

theorem state_zero_label : state 0 = lp.single 2 0 (1 : ℂ) := by
  apply lp.ext
  funext n
  cases n <;> simp [state_apply, amplitude, intensity]

theorem poisson_step (α : ℂ) (n : ℕ) :
    ((n : ℝ) + 1) * poisson α (n + 1) = intensity α * poisson α n := by
  unfold poisson
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem poisson_mean (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) * poisson α n) (intensity α) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, poisson_step,
    Finset.sum_range_one, zero_mul, sub_zero, mul_one] using
    (poisson_hasSum α).mul_left (intensity α)

theorem poisson_factorial_moment (α : ℂ) :
    HasSum (fun n : ℕ => ((n : ℝ) - 1) * (n * poisson α n)) (intensity α ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_sub_cancel_right, poisson_step,
    Finset.sum_range_one, zero_mul, mul_zero, sub_zero]
  simpa only [sq, mul_left_comm (intensity α)] using (poisson_mean α).mul_left (intensity α)

theorem poisson_second (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * poisson α n) (intensity α ^ 2 + intensity α) := by
  refine ((poisson_factorial_moment α).add (poisson_mean α)).congr_fun ?_
  intro n
  ring

theorem poisson_variance (α : ℂ) :
    HasSum (fun n : ℕ => ((n : ℝ) - intensity α) ^ 2 * poisson α n) (intensity α) := by
  have h := ((poisson_second α).sub ((poisson_mean α).mul_left (2 * intensity α))).add
    ((poisson_hasSum α).mul_left (intensity α ^ 2))
  rw [show intensity α ^ 2 + intensity α - 2 * intensity α * intensity α +
      intensity α ^ 2 * 1 = intensity α by ring] at h
  refine h.congr_fun ?_
  intro n
  ring

theorem number_mean (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖state α n‖ ^ 2) (intensity α) := by
  simp_rw [poisson_weight]
  exact poisson_mean α

theorem number_variance (α : ℂ) :
    HasSum (fun n : ℕ => ((n : ℝ) - intensity α) ^ 2 * ‖state α n‖ ^ 2) (intensity α) := by
  simp_rw [poisson_weight]
  exact poisson_variance α

/-- The coherent-state kernel, with the inner product linear in the second entry. -/
theorem overlap (α β : ℂ) :
    ⟪state α, state β⟫_ℂ =
      Complex.exp (((-(intensity α + intensity β) / 2 : ℝ) : ℂ) + conj α * β) := by
  have hs : HasSum (fun n : ℕ => (conj α * β) ^ n / n.factorial)
      (Complex.exp (conj α * β)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  apply (lp.hasSum_inner (𝕜 := ℂ) (state α) (state β)).unique
  refine (hs.mul_left _).congr_fun ?_
  intro n
  have hd : (Real.sqrt n.factorial : ℂ) ^ 2 = (n.factorial : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [RCLike.inner_apply, state_apply, amplitude, map_mul, map_div₀, map_pow,
    Complex.conj_ofReal, mul_pow]
  rw [show -(intensity α + intensity β) / 2 = -intensity α / 2 + -intensity β / 2 by ring,
    Real.exp_add, Complex.ofReal_mul, ← hd]
  ring

theorem overlap_sq (α β : ℂ) :
    ‖⟪state α, state β⟫_ℂ‖ ^ 2 = Real.exp (-‖α - β‖ ^ 2) := by
  rw [overlap, Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp [intensity, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem nonorthogonal (α β : ℂ) : ⟪state α, state β⟫_ℂ ≠ 0 := by
  rw [overlap]
  exact Complex.exp_ne_zero _

/-- Reconstruct a state in any chosen complete number basis. -/
def inBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ℕ ℂ H) (α : ℂ) := B.repr.symm (state α)

theorem inBasis_coeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ℕ ℂ H) (α : ℂ) (n : ℕ) :
    B.repr (inBasis B α) n = amplitude α n := by
  rw [inBasis, LinearIsometryEquiv.apply_symm_apply, state_apply]

theorem norm_inBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis ℕ ℂ H) (α : ℂ) : ‖inBasis B α‖ = 1 := by
  rw [inBasis, LinearIsometryEquiv.norm_map, norm_state]

end QM.Coherent
end
