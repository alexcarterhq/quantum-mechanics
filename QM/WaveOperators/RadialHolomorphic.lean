module

public import QM.WaveOperators.RadialPackets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The radial generating family is holomorphic in Hilbert norm

Taking the derivative of the divided packet cancels `1/r`. On each
smaller right half-plane an ordinary real packet dominates all slopes
in `L²`. No evaluation of an equivalence class at a prescribed point
is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.Laplace

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)

def right : Set ℂ := {z | 0 < z.re}

theorem right_open : IsOpen right := isOpen_lt continuous_const Complex.continuous_re

theorem right_convex : Convex ℝ right := convex_halfSpace_re_gt _

theorem right_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} (hf : AnalyticOnNhd ℂ f right) (hg : AnalyticOnNhd ℂ g right)
    (he : ∀ x : ℝ, 0 < x → f x = g x) : EqOn f g right := by
  have h : Tendsto Complex.ofReal (𝓝[≠] (1 : ℝ)) (𝓝[≠] ((1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun hx' => hx (Complex.ofReal_injective hx')
  refine hf.eqOn_of_preconnected_of_frequently_eq hg right_convex.isPreconnected
    (show ((1 : ℝ) : ℂ) ∈ right from (zero_lt_one : (0:ℝ) < 1)) (h.frequently ?_)
  refine Eventually.frequently ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)] with x hx
  exact he x hx

theorem slope_bound {f f' : ℂ → ℂ} {S : Set ℂ} {C : ℝ} {z w : ℂ}
    (hs : Convex ℝ S) (hd : ∀ x ∈ S, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ S, ‖f' x‖ ≤ C) (hz : z ∈ S) (hw : w ∈ S) (hne : w ≠ z) :
    ‖_root_.slope f z w‖ ≤ C := by
  have ht := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hb hz hw
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    mul_comm]
  exact ht

theorem divided_hasDerivAt {q : Space 3} (hq : q ≠ 0) (z : ℂ) :
    HasDerivAt (fun w => divided P w q) (-kernel P z q) z := by
  have hm : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
  have hd := ((((hasDerivAt_id' z).mul_const (‖q‖ : ℂ)).neg.cexp.mul_const
    (toFun P q : ℂ)).const_mul ((‖q‖ : ℂ)⁻¹))
  convert hd using 1
  · rfl
  · simp only [Pi.neg_apply,kernel]
    field_simp

theorem source_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (source A P) (-packet A P z) z := by
  let c := z.re / 2
  have hc : 0 < c := half_pos hz
  have hsv : ∀ᶠ w in 𝓝[≠] z, c < w.re :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (half_lt_self hz))
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  refine tendsto_L2 (fun w q => _root_.slope (fun u => divided P u q) z w)
    (kernel_mem A P (z := c) hc) ?_ ?_ ?_
  · filter_upwards [hsv] with w hw
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (w-z)⁻¹ (source A P w - source A P z),
      Lp.coeFn_sub (source A P w) (source A P z),source_ae A P hz,source_ae A P (hc.trans hw)]
      with q hm hs hz' hw'
    simp only [hm, hs, Pi.smul_apply,Pi.sub_apply,hz',hw',slope_def_module]
  · filter_upwards [hsv,self_mem_nhdsWithin] with w hw hne
    filter_upwards [ae_nonzero] with q hq
    refine slope_bound (f' := fun u => -kernel P u q) (convex_halfSpace_re_gt c)
      (fun u _ => divided_hasDerivAt P hq u) ?_ (half_lt_self hz) hw hne
    intro u hu
    rw [norm_neg,kernel_norm,kernel_norm,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (show c < u.re from hu).le (norm_nonneg _)))) (norm_nonneg _)
  · filter_upwards [ae_nonzero,Lp.coeFn_neg (packet A P z),packet_ae A P hz] with q hq hn hp
    rw [hn,Pi.neg_apply,hp]
    exact hasDerivAt_iff_tendsto_slope.mp (divided_hasDerivAt P hq z)

theorem source_analytic : AnalyticOnNhd ℂ (source A P) right :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (source_hasDerivAt A P hz).differentiableAt.differentiableWithinAt) right_open

theorem packet_analytic : AnalyticOnNhd ℂ (packet A P) right := by
  refine ((source_analytic A P).deriv.neg).congr right_open ?_
  intro z hz
  change -deriv (source A P) z = _
  rw [(source_hasDerivAt A P hz).deriv, neg_neg]

end QM.WaveOperators.Dollard.Laplace
