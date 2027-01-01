module

public import QM.WaveOperators.StationaryPhase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cyclicity for multiplication by the radius

The span of the radial modulations of `u` contains in its closure
every square-integrable multiple `g(‖q‖)u` with Borel `g`. The proof
uses uniqueness of characteristic functions, polarization and a
truncation argument. The multiplier may be singular at the origin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Complex
open scoped Topology InnerProductSpace ENNReal ComplexConjugate

namespace QM.WaveOperators.Radial

local notation "H" => SpaceDHilbertSpace 3

def law (x : H) : Measure ℝ := (density x).map (fun q => ‖q‖)

instance law_finite (x : H) : IsFiniteMeasure (law x) := by unfold law; infer_instance

abbrev op (f : Channel.BorelMultiplier) : H →L[ℂ] H := f.multiply measurable_norm

theorem op_ae (f : Channel.BorelMultiplier) (x : H) :
    op f x =ᵐ[volume] fun q => f.val ‖q‖ * x q := f.multiply_ae measurable_norm _

theorem expectation (f : Channel.BorelMultiplier) (x : H) :
    ⟪x,op f x⟫_ℂ = ∫ r, f.val r ∂law x := by
  have hm : AEMeasurable (fun q => ENNReal.ofReal (‖x q‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable x).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [law,integral_map measurable_norm.aemeasurable f.measurable.aestronglyMeasurable,
    L2.inner_def,density,integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [op_ae f x] with q h
  rw [h,RCLike.inner_apply,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul]
  change _ * x q * conj (x q) = _
  rw [mul_assoc,Complex.mul_conj',Complex.ofReal_pow,mul_comm]

def character (t : ℝ) : Channel.BorelMultiplier :=
  ⟨fun r => exp (t * (r : ℂ) * I),by fun_prop,1,fun r => by
    rw [← ofReal_mul,norm_exp_ofReal_mul_I]⟩

theorem charFun_eq (x : H) (t : ℝ) : charFun (law x) t = ⟪x,op (character t) x⟫_ℂ := by
  rw [charFun_apply_real,expectation]
  rfl

theorem char_adjoint (x y : H) (t : ℝ) :
    ⟪x,op (character t) y⟫_ℂ = ⟪op (character (-t)) x,y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [op_ae (character t) y,op_ae (character (-t)) x] with q h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,RCLike.inner_apply]
  simp [character,← Complex.exp_conj,mul_comm,mul_left_comm,mul_assoc]

variable (x y : H) (h : ∀ t : ℝ, ⟪y,op (character t) x⟫_ℂ = 0)

include h in
theorem law_eq (c : ℂ) : law (y + c • x) = law (y - c • x) := by
  apply Measure.ext_of_charFun
  funext t
  have ht : ⟪x,op (character t) y⟫_ℂ = 0 := by
    rw [char_adjoint,← inner_conj_symm,h (-t),map_zero]
  rw [charFun_eq,charFun_eq,map_add,map_sub,map_smul]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,h t,ht,mul_zero]
  ring

include h in
theorem bounded_orthogonal (f : Channel.BorelMultiplier) : ⟪y,op f x⟫_ℂ = 0 := by
  have he (c : ℂ) : c * ⟪y,op f x⟫_ℂ + conj c * ⟪x,op f y⟫_ℂ = 0 := by
    have hu : ⟪y + c • x,op f (y + c • x)⟫_ℂ = ⟪y - c • x,op f (y - c • x)⟫_ℂ := by
      rw [expectation,expectation,law_eq x y h c]
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,inner_smul_left,inner_smul_right] at hu
    linear_combination hu / 2
  have h₁ := he 1
  have h₂ := he I
  rw [map_one,one_mul,one_mul] at h₁
  rw [conj_I,neg_mul,← sub_eq_add_neg,← mul_sub] at h₂
  have h₃ := (mul_eq_zero.mp h₂).resolve_left I_ne_zero
  linear_combination h₁ / 2 + h₃ / 2

def truncate {g : ℝ → ℂ} (hg : Measurable g) (t : ℝ) : Channel.BorelMultiplier :=
  ⟨{r | ‖g r‖ ≤ t}.indicator g,hg.indicator (measurableSet_le hg.norm measurable_const),
    max t 0,fun r => by
      by_cases hr : r ∈ {r | ‖g r‖ ≤ t}
      · rw [indicator_of_mem hr]
        exact le_trans hr (le_max_left _ _)
      · rw [indicator_of_notMem hr,norm_zero]
        exact le_max_right _ _⟩

theorem truncate_tendsto {g : ℝ → ℂ} (hg : Measurable g) {v : H}
    (hv : v =ᵐ[volume] fun q => g ‖q‖ * x q) :
    Tendsto (fun t => op (truncate hg t) x) atTop (𝓝 v) := by
  refine tendsto_L2 (fun t q => (truncate hg t).val ‖q‖ * x q) (Lp.memLp v)
    (Eventually.of_forall fun t => op_ae _ _) ?_ ?_
  · refine Eventually.of_forall fun t => ?_
    filter_upwards [hv] with q hq
    by_cases he : ‖g ‖q‖‖ ≤ t
    · simp [truncate,he,hq]
    · simp [truncate,he]
  · filter_upwards [hv] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖g ‖q‖‖] with t ht
    simp [truncate,ht,hq]

include h in
theorem orthogonal {g : ℝ → ℂ} (hg : Measurable g) {v : H}
    (hv : v =ᵐ[volume] fun q => g ‖q‖ * x q) : ⟪y,v⟫_ℂ = 0 := by
  have ht := (tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) (truncate_tendsto x hg hv)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun t => (bounded_orthogonal x y h (truncate hg t)).symm))

theorem mem_of_character {L : Submodule ℂ H} (hc : IsClosed (L : Set H))
    (hx : ∀ t : ℝ, op (character t) x ∈ L)
    {g : ℝ → ℂ} (hg : Measurable g) {v : H}
    (hv : v =ᵐ[volume] fun q => g ‖q‖ * x q) : v ∈ L := by
  let : CompleteSpace L := hc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal L,Submodule.mem_orthogonal]
  intro w hw
  apply orthogonal x w _ hg hv
  exact fun t => (Submodule.mem_orthogonal' _ _).mp hw _ (hx t)

end QM.WaveOperators.Radial
