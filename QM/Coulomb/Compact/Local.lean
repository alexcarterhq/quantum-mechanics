module

public import QM.Coulomb.Compact.Evaluation
import Mathlib.Tactic.Positivity

/-!
# Local convergence and a uniform Coulomb tail estimate

On a fixed ball the integrable weight |x|⁻² controls the difference
between two terms of a pointwise Cauchy sequence. The L² bound controls
the tail, uniformly in both indices.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Filter Constants
open scoped SchwartzMap FourierTransform InnerProductSpace Topology

private def density (f : 𝓢(Space 3, ℂ)) (x : Space 3) : ℝ :=
  (‖x‖ ^ 2)⁻¹ * ‖f x‖ ^ 2

private theorem measurable_density (f : 𝓢(Space 3, ℂ)) :
    Measurable (density f) :=
  (measurable_norm.pow_const 2).inv.mul (f.continuous.norm.measurable.pow_const 2)

private theorem density_bound (f : 𝓢(Space 3, ℂ)) {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M)
    (x : Space 3) : ‖density f x‖ ≤ (‖x‖ ^ 2)⁻¹ * M ^ 2 := by
  rw [density, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) _) (by positivity)

private theorem local_limit (f : ℕ → 𝓢(Space 3, ℂ)) {M R : ℝ} (hR : 0 < R)
    (hM : ∀ n x, ‖f n x‖ ≤ M) (hc : ∀ x, CauchySeq (fun n => f n x)) :
    Tendsto (fun n : ℕ × ℕ =>
      ∫ x in Metric.ball 0 R, density (f n.1 - f n.2) x) atTop (𝓝 0) := by
  have hi : Integrable (fun x : Space 3 => (‖x‖ ^ 2)⁻¹) (volume.restrict (Metric.ball 0 R)) :=
    pole_sq_integrable hR
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n : ℕ × ℕ => density (f n.1 - f n.2)) (f := fun _ => 0) (l := atTop)
    (fun x => (‖x‖ ^ 2)⁻¹ * (M + M) ^ 2)
    (Eventually.of_forall fun _ => (measurable_density _).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall
      (density_bound _ (fun x => by
        rw [_root_.sub_apply]
        exact (norm_sub_le _ _).trans (add_le_add (hM n.1 x) (hM n.2 x)))))
    (hi.mul_const _) (Eventually.of_forall fun x => by
      have h := cauchySeq_iff_tendsto_dist_atTop_0.mp (hc x)
      simpa only [density, _root_.sub_apply, dist_eq_norm_sub, zero_pow (by decide : 2 ≠ 0),
        mul_zero] using (h.pow 2).const_mul ((‖x‖ ^ 2)⁻¹))
  simpa only [integral_zero] using ht

private theorem local_tail (f : 𝓢(Space 3, ℂ)) {M R : ℝ} (hR : 0 < R)
    (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ x, density f x) ≤ (∫ x in Metric.ball 0 R, density f x) +
      (R ^ 2)⁻¹ * ‖schwartzIncl volume f‖ ^ 2 := by
  have hi : Integrable (fun x : Space 3 => (‖x‖ ^ 2)⁻¹) (volume.restrict (Metric.ball 0 R)) :=
    pole_sq_integrable hR
  have hi' : IntegrableOn (density f) (Metric.ball 0 R) :=
    (hi.mul_const (M ^ 2)).mono' (measurable_density f).aestronglyMeasurable
      (Eventually.of_forall (density_bound f hM))
  have hm := f.memLp 2 (by norm_num) volume
  have ht := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hb := hi'.integrable_indicator measurableSet_ball
  rw [norm_schwartz_sq, ← integral_const_mul, ← integral_indicator measurableSet_ball,
    ← integral_add hb (ht.const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
    (hb.add (ht.const_mul _)) (Eventually.of_forall fun x => ?_)
  · change 0 ≤ density f x
    unfold density
    positivity
  · change density f x ≤ (Metric.ball 0 R).indicator (density f) x + (R ^ 2)⁻¹ * ‖f x‖ ^ 2
    by_cases hx : x ∈ Metric.ball 0 R
    · rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_right (by positivity)
    rw [Set.indicator_of_notMem hx, zero_add]
    have hp : R ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hR.le hp _)) (sq_nonneg _)

variable (H : HydrogenAtom 3)

/-- Restriction of the singular potential to Schwartz test functions. -/
def coreV (f : 𝓢(Space 3, ℂ)) : SpaceDHilbertSpace 3 :=
  H.potentialOperator ⟨_, kinetic_le_potential H (schwartz_kinetic _ f)⟩

theorem coreV_sub (f g : 𝓢(Space 3, ℂ)) :
    coreV H (f - g) = coreV H f - coreV H g := by
  unfold coreV
  rw [← H.potentialOperator.map_sub]
  exact congrArg H.potentialOperator (Subtype.ext (map_sub (schwartzIncl volume) f g))

private theorem coreV_estimate (f g : 𝓢(Space 3, ℂ)) {M B R : ℝ} (hR : 0 < R)
    (hf : ∀ x, ‖f x‖ ≤ M) (hg : ∀ x, ‖g x‖ ≤ M)
    (hf' : ‖schwartzIncl volume f‖ ≤ B) (hg' : ‖schwartzIncl volume g‖ ≤ B) :
    dist (coreV H f) (coreV H g) ^ 2 ≤ H.k ^ 2 *
      ((∫ x in Metric.ball 0 R, density (f - g) x) + (R ^ 2)⁻¹ * (B + B) ^ 2) := by
  rw [dist_eq_norm_sub, ← coreV_sub, coreV, potential_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hx (x) : ‖(f - g) x‖ ≤ M + M := by
    rw [_root_.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hf x) (hg x))
  refine (local_tail _ hR hx).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)))
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add hf' hg')

/-- Compactness mechanism for the Coulomb multiplier. No condition on the
sign of the coupling is needed. -/
theorem potential_cauchy (f : ℕ → 𝓢(Space 3, ℂ)) {M B : ℝ}
    (hM : ∀ n x, ‖f n x‖ ≤ M) (hB : ∀ n, ‖schwartzIncl volume (f n)‖ ≤ B)
    (hc : ∀ x, CauchySeq (fun n => f n x)) :
    CauchySeq (fun n => coreV H (f n)) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.mpr (tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall fun _ => ha.trans_le dist_nonneg, fun ε hε => ?_⟩)
  have ht : Tendsto (fun R : ℝ => H.k ^ 2 * ((R ^ 2)⁻¹ * (B + B) ^ 2)) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).mul_const ((B + B) ^ 2)).const_mul (H.k ^ 2)
  obtain ⟨R, hR, htail⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (pow_pos hε 2))).exists
  have h := ((local_limit f hR hM hc).add_const ((R ^ 2)⁻¹ * (B + B) ^ 2)).const_mul
    (H.k ^ 2)
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const htail] with n hn
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp ((coreV_estimate H _ _ hR
    (hM n.1) (hM n.2) (hB n.1) (hB n.2)).trans_lt hn)

/-- Every sequence of test functions bounded in the graph norm of K
admits a subsequence on which the Coulomb multiplier converges in L². -/
theorem core_compact (f : ℕ → 𝓢(Space 3, ℂ)) {B C : ℝ}
    (hB : ∀ n, ‖schwartzIncl volume (f n)‖ ≤ B)
    (hC : ∀ n, ‖H.kineticOperator ⟨_, schwartz_kinetic _ (f n)⟩‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => coreV H (f (φ n))) := by
  let Q := H.toSpaceDQuantumSystem
  have hb (n) : ‖graphProfile Q (f n)‖ ≤ C + B :=
    (graphProfile_norm Q (f n)).trans (add_le_add (hC n) (hB n))
  obtain ⟨φ, hφ, hc⟩ := pointwise_subsequence Q f hb
  exact ⟨φ, hφ, potential_cauchy H (fun n => f (φ n)) (fun n x =>
    (evaluation_bound Q _ x).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
    (fun n => hB _) hc⟩

end QM.Coulomb.Compact

end
