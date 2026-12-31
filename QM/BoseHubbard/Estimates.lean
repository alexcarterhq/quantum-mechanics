module

public import QM.BoseHubbard.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear hopping and quadratic pair energy

The hopping term grows at most linearly in k. For Uᵢ ≥ u > 0 the
diagonal interaction grows quadratically with a linear correction,
by counting identical-site pairs and Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

variable {ι : Type*} [Fintype ι] {k : ℕ}

def scale (A : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

theorem scale_nonneg (A : Matrix ι ι ℂ) : 0 ≤ scale A := by
  unfold scale
  positivity

theorem number_on_sector (x : (number ι).domain) (hx : x.val ∈ sector ι k) :
    number ι x = (k : ℂ) • x.val := by
  apply lp.ext
  funext n
  rw [number_apply]
  change _ = (k : ℂ) * x.val n
  by_cases h : grade n = k
  · rw [h]
  rw [hx n h, mul_zero, mul_zero]

theorem grade_square_le (n : Occupation ι) :
    (grade n : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (n i : ℝ) ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1 : ℝ)) (fun i => (n i : ℝ))
  simpa only [grade, Nat.cast_sum, one_mul, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] using hc

theorem twice_interaction_lower {U : ι → ℝ} {u : ℝ} (h : ∀ i, u ≤ U i)
    (n : Occupation ι) :
    u * (∑ i, (n i : ℝ) ^ 2) ≤ 2 * interaction U n + u * grade n := by
  rw [interaction, grade, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith [mul_le_mul_of_nonneg_right (h i) (pair_nonneg (n i))]

theorem interaction_lower {U : ι → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : ∀ i, u ≤ U i)
    (n : Occupation ι) :
    u * (grade n : ℝ) ^ 2 - u * Fintype.card ι * grade n ≤
      (2 * Fintype.card ι : ℝ) * interaction U n := by
  have h₁ := mul_le_mul_of_nonneg_left (grade_square_le n) hu
  have h₂ := mul_le_mul_of_nonneg_left (twice_interaction_lower h n)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  linarith

variable [DecidableEq ι]

/-- A quantitative hopping bound on an arbitrary symmetric k-particle wavefunction. -/
theorem hopping_bound (A : Matrix ι ι ℂ) (ψ : symmetricSector ι k) :
    ‖tensorSum A k ψ.val‖ ≤ scale A * ((k : ℝ) * ‖ψ.val‖) := by
  have hn : pack ψ.val ∈ (number ι).domain := by
    rw [← dGamma_identity]
    exact core_le_dGamma _ (sector_le_core (pack_mem _))
  let x : (number ι).domain := ⟨_, hn⟩
  let y := Submodule.inclusion (number_domain_le_dGamma A) x
  have hx : x.val ∈ sector ι k := pack_mem _
  have hy : y.val ∈ sector ι k := hx
  have hb := dGamma_norm_le A x
  change ‖dGamma A y‖ ≤ scale A * ‖number ι x‖ at hb
  rw [← coordinates_norm (dGamma_sector A y hy), coordinates_dGamma,
    number_on_sector x hx, norm_smul, Complex.norm_natCast] at hb
  change ‖tensorSum A k (coordinates ι k (pack ψ.val))‖ ≤
    scale A * ((k : ℝ) * ‖pack ψ.val‖) at hb
  rwa [coordinates_pack ψ.property, pack_norm ψ.property] at hb

theorem potential_lower {U : ι → ℝ} {u : ℝ} (hu : 0 ≤ u) (h : ∀ i, u ≤ U i)
    (ψ : Ordered ι k) :
    (u * (k : ℝ) ^ 2 - u * Fintype.card ι * k) * ‖ψ‖ ≤
      (2 * Fintype.card ι : ℝ) * ‖potential U k ψ‖ := by
  let a := u * (k : ℝ) ^ 2 - u * Fintype.card ι * k
  let b : ℝ := 2 * Fintype.card ι
  change a * ‖ψ‖ ≤ b * ‖potential U k ψ‖
  have hb : 0 ≤ b := by unfold b; positivity
  by_cases ha : 0 ≤ a
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have he : a ≤ b * interaction U (occupancy p) := by
      simpa only [a, b, grade_occupancy] using interaction_lower hu h (occupancy p)
    rw [potential_apply, norm_mul,
      mul_pow ‖(interaction U (occupancy p) : ℂ)‖, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← mul_assoc, ← mul_pow b]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha he 2) (sq_nonneg _)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (norm_nonneg _)).trans
    (mul_nonneg hb (norm_nonneg _))

def correction (A : Matrix ι ι ℂ) (u : ℝ) : ℝ :=
  u * Fintype.card ι + 2 * Fintype.card ι * scale A

theorem block_lower (A : Matrix ι ι ℂ) {U : ι → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, u ≤ U i) (ψ : symmetricSector ι k) :
    (u * (k : ℝ) ^ 2 - correction A u * k) * ‖ψ.val‖ ≤
      (2 * Fintype.card ι : ℝ) * ‖block A U k ψ.val‖ := by
  have he : potential U k ψ.val = block A U k ψ.val - tensorSum A k ψ.val :=
    (add_sub_cancel_left (tensorSum A k ψ.val) (potential U k ψ.val)).symm
  have h₁ := potential_lower hu h ψ.val
  rw [he] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl (hopping_bound A ψ))) (by positivity))
  rw [correction]
  linarith

end QM.BoseHubbard
end
