module

public import QM.Coulomb.Operator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial dilation on L²

We use the unnormalized dilation Dₛψ(x) = ψ(sx), s > 0. Its norm is
s^(−d/2). For s ≥ 1 the dilations are contractions. They converge
strongly to the identity from the right, including on singular states.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Filter
open scoped SchwartzMap InnerProductSpace Topology

variable {d : ℕ} {s : ℝ}

theorem scaled_memLp (hs : 0 < s) (ψ : SpaceDHilbertSpace d) :
    MemLp (fun x : Space d => ψ (s • x)) 2 volume := by
  have hi : Integrable (fun x : Space d => ‖ψ x‖ ^ 2) volume :=
    (Lp.memLp ψ).norm.integrable_sq
  have hm : Measurable (fun x : Space d => s • x) := by fun_prop
  have hc : AEStronglyMeasurable (fun x : Space d => ψ (s • x)) volume :=
    ((Lp.stronglyMeasurable ψ).comp_measurable hm).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hc).mpr
  exact MeasureTheory.Integrable.comp_smul hi hs.ne'

def dilationLinear (hs : 0 < s) :
    SpaceDHilbertSpace d →ₗ[ℂ] SpaceDHilbertSpace d where
  toFun ψ := (scaled_memLp hs ψ).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(scaled_memLp hs (f+g)).coeFn_toLp, Lp.coeFn_add
      ((scaled_memLp hs f).toLp _) ((scaled_memLp hs g).toLp _),
      (scaled_memLp hs f).coeFn_toLp, (scaled_memLp hs g).coeFn_toLp,
      (Measure.quasiMeasurePreserving_smul volume hs.ne').ae_eq_comp (Lp.coeFn_add f g)]
      with x h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₅.trans ((congrArg₂ (· + ·) h₃ h₄).symm.trans h₂.symm))
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [(scaled_memLp hs (z • f)).coeFn_toLp,
      Lp.coeFn_smul z ((scaled_memLp hs f).toLp _), (scaled_memLp hs f).coeFn_toLp,
      (Measure.quasiMeasurePreserving_smul volume hs.ne').ae_eq_comp (Lp.coeFn_smul z f)]
      with x h₁ h₂ h₃ h₄
    exact h₁.trans (h₄.trans ((congrArg (z • ·) h₃).symm.trans h₂.symm))

theorem dilationLinear_sq (hs : 0 < s) (ψ : SpaceDHilbertSpace d) :
    ‖dilationLinear hs ψ‖ ^ 2 =
      (s ^ Module.finrank ℝ (Space d))⁻¹ * ‖ψ‖ ^ 2 := by
  rw [l2_norm, l2_norm]
  refine (integral_congr_ae ?_).trans (Measure.integral_comp_smul_of_nonneg volume
    (fun x : Space d => ‖ψ x‖ ^ 2) s (hR := hs.le))
  filter_upwards [(scaled_memLp hs ψ).coeFn_toLp] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx

/-- Unnormalized dilation. At nonpositive scales it is defined to be zero. -/
def dilation (s : ℝ) : SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d :=
  if hs : 0 < s then
    (dilationLinear hs).mkContinuous (Real.sqrt ((s ^ Module.finrank ℝ (Space d))⁻¹)) fun ψ => by
      apply le_of_eq
      have hi := congrArg Real.sqrt (dilationLinear_sq hs ψ)
      rwa [Real.sqrt_mul (by positivity : 0 ≤ (s ^ Module.finrank ℝ (Space d))⁻¹),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hi
  else 0

theorem dilation_ae (hs : 0 < s) (ψ : SpaceDHilbertSpace d) :
    ⇑(dilation s ψ) =ᵐ[volume] fun x => ψ (s • x) := by
  rw [dilation, dite_eq_left hs]
  exact (scaled_memLp hs ψ).coeFn_toLp

theorem dilation_sq (hs : 0 < s) (ψ : SpaceDHilbertSpace d) :
    ‖dilation s ψ‖ ^ 2 = (s ^ Module.finrank ℝ (Space d))⁻¹ * ‖ψ‖ ^ 2 := by
  rw [dilation, dite_eq_left hs]
  exact dilationLinear_sq hs ψ

theorem dilation_contraction (hs : 1 ≤ s) (ψ : SpaceDHilbertSpace d) :
    ‖dilation s ψ‖ ≤ ‖ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [dilation_sq (by linarith : 0 < s)]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))

theorem dilation_schwartz_ae (hs : 0 < s) (f : 𝓢(Space d, ℂ)) :
    ⇑(dilation s (schwartzIncl volume f)) =ᵐ[volume] fun x => f (s • x) :=
  (dilation_ae hs _).trans ((Measure.quasiMeasurePreserving_smul volume hs.ne').ae_eq_comp
    (SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f))

private theorem dilation_inner (f : 𝓢(Space d, ℂ)) :
    Tendsto (fun s : ℝ => ⟪dilation s (schwartzIncl volume f), schwartzIncl volume f⟫_ℝ)
      (𝓝[>] (1:ℝ)) (𝓝 (‖schwartzIncl volume f‖ ^ 2)) := by
  let F := fun (s : ℝ) (x : Space d) => ⟪f (s • x), f x⟫_ℝ
  let c := SchwartzMap.seminorm ℝ 0 0 f
  have ht : Tendsto (fun s => ∫ x, F s x) (𝓝[>] (1:ℝ)) (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => c * ‖f x‖)
      (.of_forall fun s => ?_) (.of_forall fun s => .of_forall fun x => ?_)
      ((f.integrable (μ := volume)).norm.const_mul c) (.of_forall fun x => ?_)
    · have hm : Continuous (fun x : Space d => f (s • x)) :=
        f.continuous.comp (show Continuous (fun x : Space d => s • x) by fun_prop)
      exact (hm.inner f.continuous).aestronglyMeasurable
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ _) (norm_nonneg _))
    · have h : Continuous (fun s : ℝ => F s x) :=
        (f.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const
      have h1 : F 1 x = ‖f x‖ ^ 2 := by rw [show F 1 x = ⟪f x,f x⟫_ℝ by simp only [F, one_smul],
        real_inner_self_eq_norm_sq]
      rw [← h1]
      exact (h.tendsto _).mono_left nhdsWithin_le_nhds
  rw [norm_schwartz_sq]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := zero_lt_one.trans hs
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dilation_schwartz_ae hs' f,
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f] with x h₁ h₂
  exact congrArg₂ (inner ℝ) h₁.symm h₂.symm

theorem dilation_schwartz_limit (f : 𝓢(Space d, ℂ)) :
    Tendsto (fun s => dilation s (schwartzIncl volume f)) (𝓝[>] (1:ℝ))
      (𝓝 (schwartzIncl volume f)) := by
  let u := schwartzIncl volume f
  have hi := dilation_inner f
  have hb := (tendsto_const_nhds (x := 2 * ‖u‖ ^ 2)).sub (hi.const_mul 2)
  change Tendsto (fun s => 2 * ‖u‖ ^ 2 - 2 * ⟪dilation s u, u⟫_ℝ)
    (𝓝[>] (1:ℝ)) (𝓝 (2 * ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2)) at hb
  rw [sub_self] at hb
  have hs : Tendsto (fun s => ‖dilation s u - u‖ ^ 2) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hl := pow_le_pow_left₀ (norm_nonneg _) (dilation_contraction (le_of_lt hs) u) 2
    rw [norm_sub_sq_real]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

/-- Strong convergence at unit scale, proved by approximation with Schwartz states. -/
theorem dilation_limit (u : SpaceDHilbertSpace d) :
    Tendsto (fun s => dilation s u) (𝓝[>] (1:ℝ)) (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : DenseRange (schwartzIncl (d := d) volume) := SchwartzSubmodule.dense d volume
  obtain ⟨f, hf⟩ := Metric.mem_closure_range_iff.mp (hd u) (ε/3) (by positivity)
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (dilation_schwartz_limit f)
    (ε/3) (by positivity)] with s hs hnear
  let v := schwartzIncl volume f
  have hu : dist (dilation s u) (dilation s v) ≤ dist u v := by
    rw [_root_.dist_eq_norm, _root_.dist_eq_norm, ← map_sub]
    exact dilation_contraction (le_of_lt hs) _
  have h₁ := dist_triangle (dilation s u) (dilation s v) u
  have h₂ := dist_triangle (dilation s v) v u
  rw [dist_comm v u] at h₂
  change dist u v < ε / 3 at hf
  change dist (dilation s v) v < ε / 3 at hnear
  linarith

end QM.Coulomb
