module

public import QM.SpeedLimit.Spin
public import QM.SpeedLimit.Spectral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeated observations of an initial ray

A successful branch uses the unnormalized operation P U(τ) P. Its squared
norm is the joint probability of all the successes. Keeping the amplitude
also resolves the phase that survives continuous observation. The estimates
do not divide by the energy spread or by a postselection probability.

See Facchi and Ligabò, arXiv:0911.2201, especially the one-dimensional
product formula. We assume finite energy variance for the quantitative bound.
-/

@[expose] public section
noncomputable section

namespace QM.Zeno

open Filter
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (x : H) (U : ℝ → H →L[ℂ] H)

/-- Projection onto a normalized initial vector. -/
def ray : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x x

theorem ray_projection [CompleteSpace H] (hx : ‖x‖ = 1) : IsStarProjection (ray x) :=
  InnerProductSpace.isStarProjection_rankOne_self hx

theorem ray_apply (y : H) : ray x y = ⟪x, y⟫_ℂ • x := InnerProductSpace.rankOne_apply ..

theorem ray_self (hx : ‖x‖ = 1) : ray x x = x := by
  simp [ray_apply, inner_self_eq_norm_sq_to_K, hx]

/-- Coherent amplitude for no change of the ray in one time interval. -/
def amplitude (s : ℝ) : ℂ := ⟪x, U s x⟫_ℂ

/-- The selective branch after n equally spaced, successful tests in time t. -/
def product (t : ℝ) (n : ℕ) : H →L[ℂ] H := (ray x * U (t / n) * ray x) ^ n

def probability (t : ℝ) (n : ℕ) : ℝ := ‖product x U t n x‖ ^ 2

theorem compression (s : ℝ) : ray x * U s * ray x = amplitude x U s • ray x := by
  ext y
  change ray x (U s (ray x y)) = amplitude x U s • ray x y
  rw [ray_apply, ray_apply, map_smul, inner_smul_right, mul_smul, smul_comm]
  rfl

/-- For a positive number of tests, the whole operator is a scalar times P. -/
theorem product_eq [CompleteSpace H] (hx : ‖x‖ = 1) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    product x U t n = (amplitude x U (t / n)) ^ n • ray x := by
  rw [product, compression, smul_pow]
  exact congrArg _ ((ray_projection x hx).isIdempotentElem.pow_eq hn.ne')

theorem product_apply (hx : ‖x‖ = 1) (t : ℝ) (n : ℕ) :
    product x U t n x = amplitude x U (t / n) ^ n • x := by
  rw [product, compression, smul_pow, smul_apply]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change ray x ((ray x ^ n) x) = x
    rw [ih, ray_self x hx]

theorem probability_eq (hx : ‖x‖ = 1) (t : ℝ) (n : ℕ) :
    probability x U t n = (‖amplitude x U (t / n)‖ ^ 2) ^ n := by
  rw [probability, product_apply x U hx, norm_smul, hx, mul_one, norm_pow,
    ← pow_mul, Nat.mul_comm, pow_mul]

variable {x U}

private theorem overlap_le (hx : ‖x‖ = 1) (hu : ∀ s, ‖U s x‖ = 1) (s : ℝ) :
    ‖amplitude x U s‖ ≤ 1 := by
  simpa only [amplitude, hx, hu, mul_one] using norm_inner_le_norm (𝕜 := ℂ) x (U s x)

theorem probability_mem (hx : ‖x‖ = 1) (hu : ∀ s, ‖U s x‖ = 1) (t : ℝ) (n : ℕ) :
    probability x U t n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [probability_eq x U hx]
  exact ⟨by positivity, pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (overlap_le hx hu _))⟩

/-- Global quadratic loss estimate. It stays valid even after a full spin flip. -/
theorem one_loss (hx : ‖x‖ = 1) (hu : ∀ s, ‖U s x‖ = 1) {k : ℝ}
    (hs : ∀ s, Real.arccos ‖amplitude x U s‖ ≤ k * |s|) (s : ℝ) :
    1 - ‖amplitude x U s‖ ^ 2 ≤ (k * |s|) ^ 2 := by
  let a := Real.arccos ‖amplitude x U s‖
  have he : Real.cos a = ‖amplitude x U s‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (amplitude x U s)]) (overlap_le hx hu s)
  have hl : |Real.sin a| ≤ k * |s| := Real.abs_sin_le_abs.trans
    ((abs_of_nonneg (Real.arccos_nonneg _)).le.trans (hs s))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hsq
  rw [← he]
  linarith [Real.sin_sq_add_cos_sq a]

/-- A quantitative Zeno bound valid for every n ≥ 1, including zero dispersion. -/
theorem failure_bound (hx : ‖x‖ = 1) (hu : ∀ s, ‖U s x‖ = 1) {k : ℝ}
    (hs : ∀ s, Real.arccos ‖amplitude x U s‖ ≤ k * |s|) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    1 - probability x U t n ≤ (k * |t|) ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let q := ‖amplitude x U (t / n)‖ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ q - 1 by linarith) n
  rw [show 1 + (q - 1) = q by ring] at hb
  rw [probability_eq x U hx]
  calc
    1 - q ^ n ≤ (n : ℝ) * (1 - q) := by linarith
    _ ≤ (n : ℝ) * (k * |t / n|) ^ 2 :=
      mul_le_mul_of_nonneg_left (one_loss hx hu hs _) hn'.le
    _ = _ := by rw [abs_div, abs_of_pos hn']; field_simp

theorem limit (hx : ‖x‖ = 1) (hu : ∀ s, ‖U s x‖ = 1) {k : ℝ}
    (hs : ∀ s, Real.arccos ‖amplitude x U s‖ ≤ k * |s|) (t : ℝ) :
    Tendsto (probability x U t) atTop (𝓝 1) := by
  have hv : Tendsto (fun n : ℕ => (k * |t|) ^ 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (probability_mem hx hu t n).2)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact sub_le_comm.mp (failure_bound hx hu hs t hn)

/-- The phase limit only needs differentiability of the scalar amplitude at zero. -/
theorem amplitude_limit {f : ℝ → ℂ} {c : ℂ} (h0 : f 0 = 1) (hd : HasDerivAt f c 0) (t : ℝ) :
    Tendsto (fun n : ℕ => f (t / n) ^ n) atTop (𝓝 (Complex.exp (c * t))) := by
  have ht : HasDerivAt (fun r : ℝ => r * t) t 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const t
  have hcomp : HasDerivAt (fun r => f (r * t)) ((t : ℝ) • c) 0 :=
    hd.scomp_of_eq 0 ht (zero_mul t).symm
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hr := hcomp.tendsto_slope_zero.comp hi
  have hg : Tendsto (fun n : ℕ => (n : ℂ) * (f (t / n) - 1)) atTop (𝓝 (c * t)) := by
    simpa only [Function.comp_def, zero_add, zero_mul, h0, inv_inv, Complex.real_smul,
      Complex.ofReal_natCast, div_eq_mul_inv, mul_comm t, mul_comm c] using hr
  simpa using Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun n => f (t / n) - 1) hg

theorem product_limit [CompleteSpace H] (hx : ‖x‖ = 1) (hu : U 0 = 1)
    {c : ℂ} (hd : HasDerivAt (amplitude x U) c 0) (t : ℝ) :
    Tendsto (product x U t) atTop (𝓝 (Complex.exp (c * t) • ray x)) := by
  have h0 : amplitude x U 0 = 1 := by
    simp [amplitude, hu, inner_self_eq_norm_sq_to_K, hx]
  refine ((amplitude_limit h0 hd t).smul (tendsto_const_nhds (x := ray x))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (product_eq x U hx t hn).symm

end QM.Zeno
