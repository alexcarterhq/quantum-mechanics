/-
The component estimate generalizes the regularized Hardy argument in
Physlib/SpaceAndTime/Space/Integrals/Hardy.lean.
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under the Apache 2.0 license in third_party/Physlib-LICENSE.
Modified for a general field, the radial Coulomb estimate and the sharp constant.
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Hardy
public import Physlib.SpaceAndTime.Space.Integrals.Laplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp Coulomb form estimate

Apply integration by parts to the smooth vector field
`x / √(‖x‖² + ε²)`. Its length is at most one and in dimension three
its divergence is at least `2 / √(‖x‖² + ε²)`. A limit gives the quadratic
form bound with the constant needed for the first Bohr level.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open Space SchwartzMap Complex MeasureTheory Filter Topology
open scoped LineDeriv

local notation "E" => Space 3

private theorem component_bound (i : Fin 3) {g : E → ℝ} (hg : g.HasTemperateGrowth)
    (ψ : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∫ x, ∂[i] g x * ‖ψ x‖ ^ 2) ≤
      t * (∫ x, g x ^ 2 * ‖ψ x‖ ^ 2) + t⁻¹ * ∫ x, ‖∂[i] ψ x‖ ^ 2 := by
  have hz := add_conj_integral_mul_deriv i (g := fun x => (g x : ℂ))
    (by fun_prop) (fun _ => conj_ofReal _) ψ
  simp only [deriv_ofReal (hg.1.differentiable (by norm_num) _), ← ofReal_mul,
    integral_complex_ofReal, add_conj, ← ofReal_neg, ofReal_inj] at hz
  let v := fun x => (g x : ℂ) * starRingEnd ℂ (ψ x) * ∂[i] ψ x
  have h₁ : Integrable (fun x => t * (g x ^ 2 * ‖ψ x‖ ^ 2)) :=
    ((hg.pow 2).integrable_mul_norm_sq_schwartzMap (μ := volume) ψ).const_mul t
  have h₂ := (integrable_norm_sq_deriv_schwartzMap i ψ).const_mul t⁻¹
  calc
    _ ≤ 2 * ‖∫ x, v x‖ := by
      have ha := neg_abs_le (∫ x, v x).re
      have hb := abs_re_le_norm (∫ x, v x)
      unfold v at *
      linarith
    _ ≤ 2 * ∫ x, ‖v x‖ := mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm _) (by norm_num)
    _ ≤ _ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add h₁ h₂]
      apply integral_mono_of_nonneg (.of_forall fun _ => by positivity) (h₁.add h₂)
      refine .of_forall fun x => ?_
      have h := two_mul_le_add_mul_sq (a := |g x| * ‖ψ x‖) (b := ‖∂[i] ψ x‖) ht
      simp only [v, Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
        mul_pow, sq_abs] at h ⊢
      linarith

private def radial (ε : ℝˣ) (i : Fin 3) : E → ℝ :=
  (fun x : E => x i) • normRegularizedPow 3 ε (-1)

@[fun_prop] private theorem radial_growth (ε : ℝˣ) (i : Fin 3) :
    (radial ε i).HasTemperateGrowth := by
  have h := normRegularizedPow_hasTemperateGrowth 3 ε (-1)
  unfold radial
  fun_prop

private theorem radial_norm (ε : ℝˣ) (x : E) : ∑ i, radial ε i x ^ 2 ≤ 1 := by
  have h := norm_sq_add_unit_sq_pos ε x
  have hsq : normRegularizedPow 3 ε (-1) x ^ 2 = (‖x‖ ^ 2 + (ε : ℝ) ^ 2)⁻¹ := by
    rw [normRegularizedPow, ← Real.rpow_mul_natCast h.le]
    norm_num [Real.rpow_neg_one]
  change ∑ i : Fin 3, (x i * normRegularizedPow 3 ε (-1) x) ^ 2 ≤ 1
  simp only [mul_pow, hsq, ← Finset.sum_mul, ← Space.norm_sq_eq]
  rw [← div_eq_mul_inv, div_le_iff₀ h, one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem radial_div (ε : ℝˣ) (x : E) :
    2 * normRegularizedPow 3 ε (-1) x ≤ ∑ i, ∂[i] (radial ε i) x := by
  let u := normRegularizedPow 3 ε (-1) x
  let v := normRegularizedPow 3 ε (-1 - 2) x
  have hc : (‖x‖ ^ 2 + (ε : ℝ) ^ 2) * v = u := by
    change (‖x‖ ^ 2 + (ε : ℝ) ^ 2) * (‖x‖ ^ 2 + (ε : ℝ) ^ 2) ^ (((-1 : ℝ) - 2) / 2) =
      (‖x‖ ^ 2 + (ε : ℝ) ^ 2) ^ ((-1 : ℝ) / 2)
    rw [mul_comm, ← Real.rpow_add_one (norm_sq_add_unit_sq_pos ε x).ne']
    norm_num
  have hv : 0 ≤ v := (normRegularizedPow_pos 3 ε _ x).le
  have h (i : Fin 3) : ∂[i] (radial ε i) x = u - x i ^ 2 * v := by
    unfold radial
    rw [deriv_smul (eval_differentiable i x)
      ((normRegularizedPow_hasTemperateGrowth 3 ε (-1)).1.differentiable (by norm_num) x),
      deriv_component_same, deriv_normRegularizedPow, smul_eq_mul, smul_eq_mul]
    change x i * (-1 * x i * v) + 1 * u = _
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Space.norm_sq_eq]
  change 2 * u ≤ _ * u - ‖x‖ ^ 2 * v
  norm_num
  nlinarith [mul_nonneg (sq_nonneg (ε : ℝ)) hv]

private theorem smoothed_bound (ε : ℝˣ) (ψ : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∫ x, 2 * normRegularizedPow 3 ε (-1) x * ‖ψ x‖ ^ 2) ≤
      t * (∫ x, ‖ψ x‖ ^ 2) + t⁻¹ * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 := by
  let A := fun (i : Fin 3) (x : E) => ∂[i] (radial ε i) x * ‖ψ x‖ ^ 2
  let B := fun (i : Fin 3) (x : E) => (radial ε i x) ^ 2 * ‖ψ x‖ ^ 2
  have hA (i : Fin 3) : Integrable (A i) := by
    exact (by fun_prop : Function.HasTemperateGrowth (∂[i] (radial ε i))).integrable_mul_norm_sq_schwartzMap ψ
  have hB (i : Fin 3) : Integrable (B i) :=
    ((radial_growth ε i).pow 2).integrable_mul_norm_sq_schwartzMap ψ
  have hψ : Integrable (fun x => ‖ψ x‖ ^ 2) volume := by
    simpa using (by fun_prop : Function.HasTemperateGrowth (fun _ : E => (1 : ℝ))).integrable_mul_norm_sq_schwartzMap ψ
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    component_bound i (radial_growth ε i) ψ ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => hA i, ← integral_finsetSum _ fun i _ => hB i] at hsum
  calc
    _ ≤ ∫ x, ∑ i, A i x := by
      refine integral_mono_of_nonneg (.of_forall fun x =>
        mul_nonneg (mul_nonneg (by norm_num) (normRegularizedPow_pos 3 ε _ x).le) (sq_nonneg _))
        (integrable_finsetSum _ fun i _ => hA i) (.of_forall fun x => ?_)
      simp only [A, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (radial_div ε x) (sq_nonneg _)
    _ ≤ _ := hsum.trans <| by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ ht.le
      apply integral_mono (integrable_finsetSum _ fun i _ => hB i) hψ
      intro x
      simp only [B, ← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (radial_norm ε x)

private theorem smoothed_limit (x : E) (hx : x ≠ 0) (ε : ℕ → ℝˣ)
    (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => normRegularizedPow 3 (ε n) (-1) x) atTop (𝓝 ‖x‖⁻¹) := by
  have hlim := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add (hε.pow 2)).sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg x)] at hlim
  have he (n : ℕ) : normRegularizedPow 3 (ε n) (-1) x =
      (Real.sqrt (‖x‖ ^ 2 + (ε n : ℝ) ^ 2))⁻¹ := by
    rw [normRegularizedPow, Real.sqrt_eq_rpow, neg_div,
      Real.rpow_neg (norm_sq_add_unit_sq_pos (ε n) x).le]
  simp_rw [he]
  exact hlim.inv₀ (norm_ne_zero_iff.mpr hx)

/-- Sharp in the exponential ground-state limit. The value assigned to `1 / r`
at the origin is immaterial for the integral. -/
theorem coulomb_form_estimate (ψ : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    2 * (∫ x, ‖x‖⁻¹ * ‖ψ x‖ ^ 2) ≤
      t * (∫ x, ‖ψ x‖ ^ 2) + t⁻¹ * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 := by
  let ε : ℕ → ℝˣ := fun n => Units.mk0 (1 / ((n : ℝ) + 1)) (by positivity)
  have hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun (n : ℕ) (x : E) => 2 * normRegularizedPow 3 (ε n) (-1) x * ‖ψ x‖ ^ 2
  have hA (n : ℕ) : Integrable (F n) := by
    simp only [F, mul_assoc]
    exact ((normRegularizedPow_hasTemperateGrowth 3 (ε n) (-1)).integrable_mul_norm_sq_schwartzMap ψ).const_mul 2
  rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => by positivity) (by fun_prop)]
  apply ENNReal.toReal_le_of_le_ofReal
  · have hd (i : Fin 3) : 0 ≤ ∫ x, ‖∂[i] ψ x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hd i
    have hn : 0 ≤ ∫ x, ‖ψ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    positivity
  calc
    _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
      apply lintegral_mono
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      dsimp only
      rw [← mul_assoc]
      exact (ENNReal.tendsto_ofReal (((smoothed_limit x hx ε hε).const_mul 2).mul_const
        (‖ψ x‖ ^ 2))).liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
      lintegral_liminf_le fun n => by unfold F; fun_prop
    _ ≤ _ := by
      refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hA n) (ae_of_all _ fun x =>
        mul_nonneg (mul_nonneg (by norm_num) (normRegularizedPow_pos 3 (ε n) _ x).le)
          (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (smoothed_bound (ε n) ψ ht)

end QM.Coulomb
