module

public import QM.Spectral.Cyclic
public import QM.Symmetry

/-!
# Scalar representation of a vector in a cyclic spectral space

Bounded measurable functions of T applied to v are isometric to the
same functions in L² of the spectral measure of v. Passing to the
completion represents all vectors in the cyclic space and all their
spectral weights. This will identify unitary maps as pure phases.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QM.Spectral QM.Symmetry
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics WOTSpectralMeasure
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Channel

/-- A complex Borel function with a pointwise bound. -/
structure BorelMultiplier where
  val : ℝ → ℂ
  measurable : Measurable val
  bounded : ∃ C : ℝ, ∀ r, ‖val r‖ ≤ C

namespace BorelMultiplier

variable (f g : BorelMultiplier) (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem square : MemLp f.val 2 μ :=
  MemLp.of_bound f.measurable.aestronglyMeasurable f.bounded.choose
    (Eventually.of_forall f.bounded.choose_spec)

def coord : Lp ℂ 2 μ := (f.square μ).toLp _

theorem coord_ae : f.coord μ =ᵐ[μ] f.val := (f.square μ).coeFn_toLp

omit [IsFiniteMeasure μ] in
theorem l2sq (x : Lp ℂ 2 μ) : ‖x‖ ^ 2 = ∫ r, ‖x r‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem coord_dist : dist (f.coord μ) (g.coord μ) ^ 2 =
    ∫ r, ‖(f.val - g.val) r‖ ^ 2 ∂μ := by
  rw [dist_eq_norm, l2sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (f.coord μ) (g.coord μ), f.coord_ae μ, g.coord_ae μ]
    with r hr hf hg
  rw [hr, Pi.sub_apply, Pi.sub_apply, hf, hg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)
local notation "D" => resolution T sa

def operator : H →L[ℂ] H := boundedFunction T sa f.measurable f.bounded

theorem isometry (v : H) :
    dist (f.coord ((D).diagonalMeasure v)) (g.coord ((D).diagonalMeasure v)) =
      dist (f.operator T sa v) (g.operator T sa v) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, coord_dist, dist_eq_norm]
  let b : ∃ C : ℝ, ∀ r, ‖(f.val - g.val) r‖ ≤ C := by
    obtain ⟨a,ha⟩ := f.bounded
    obtain ⟨c,hc⟩ := g.bounded
    exact ⟨a+c,fun r => (norm_sub_le _ _).trans (add_le_add (ha r) (hc r))⟩
  rw [← boundedIntegral_norm_sq_eq_integral D (f.measurable.sub g.measurable) b v,
    boundedIntegral_sub D f.measurable g.measurable f.bounded g.bounded]
  rfl

theorem event_norm (v : H) {B : Set ℝ} (hb : MeasurableSet B) :
    ‖event T sa B (f.operator T sa v)‖ ^ 2 =
      ∫ r in B, ‖f.val r‖ ^ 2 ∂(D).diagonalMeasure v := by
  let g := B.indicator (fun _ : ℝ => (1 : ℂ))
  have hg : Measurable g := measurable_const.indicator hb
  have bg : ∃ C : ℝ, ∀ r, ‖g r‖ ≤ C :=
    ⟨1, fun r => by by_cases hr : r ∈ B <;> simp [g, hr]⟩
  have bgf : ∃ C : ℝ, ∀ r, ‖(g * f.val) r‖ ≤ C := by
    obtain ⟨a,ha⟩ := f.bounded
    exact ⟨a, fun r => by by_cases hr : r ∈ B <;> simp [g, hr, ha, (norm_nonneg _).trans (ha r)]⟩
  have hn := boundedIntegral_norm_sq_eq_integral D (hg.mul f.measurable) bgf v
  rw [boundedIntegral_mul D hg f.measurable bg f.bounded, boundedIntegral_indicator D hb] at hn
  refine hn.trans ?_
  rw [← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ B <;> simp [g, hr]

theorem approximate (v y : H) (hy : y ∈ eventSpan T sa v) :
    ∃ F : ℕ → BorelMultiplier, Tendsto (fun n => (F n).operator T sa v) atTop (𝓝 y) := by
  have h (n : ℕ) : ∃ g : BorelMultiplier, ‖g.operator T sa v - y‖ < 1 / ((n:ℝ)+1) := by
    obtain ⟨g,hg,hb,he⟩ := eventSpan_approximate T sa v hy (show 0 < 1 / ((n:ℝ)+1) by positivity)
    exact ⟨⟨g,hg,hb⟩,he⟩
  choose F hF using h
  refine ⟨F, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hF n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem coord_limit {v y : H} {F : ℕ → BorelMultiplier}
    (hy : Tendsto (fun n => (F n).operator T sa v) atTop (𝓝 y)) :
    ∃ u, Tendsto (fun n => (F n).coord ((D).diagonalMeasure v)) atTop (𝓝 u) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  simpa only [isometry] using Metric.cauchySeq_iff.mp hy.cauchySeq

section Cut

variable {μ : Measure ℝ} {B : Set ℝ} (hb : MeasurableSet B)

private def cut (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp u).indicator hb.nullMeasurableSet).toLp _

private theorem cut_ae (u : Lp ℂ 2 μ) : cut hb u =ᵐ[μ] B.indicator u :=
  ((Lp.memLp u).indicator hb.nullMeasurableSet).coeFn_toLp

private theorem cut_continuous : Continuous (cut (μ := μ) hb) := by
  have h (u v : Lp ℂ 2 μ) : dist (cut hb u) (cut hb v) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (cut hb u) (cut hb v), Lp.coeFn_sub u v,
      cut_ae hb u, cut_ae hb v] with r hu hv h₁ h₂
    change ‖(cut hb u - cut hb v : Lp ℂ 2 μ) r‖ ≤ ‖(u - v : Lp ℂ 2 μ) r‖
    rw [hu, hv, Pi.sub_apply, Pi.sub_apply, h₁, h₂]
    by_cases hr : r ∈ B <;> simp [hr]
  exact (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using h)).continuous

private theorem cut_norm (u : Lp ℂ 2 μ) :
    ‖cut hb u‖ ^ 2 = ∫ r in B, ‖u r‖ ^ 2 ∂μ := by
  rw [l2sq, ← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards [cut_ae hb u] with r h
  by_cases hr : r ∈ B <;> simp [h, hr]

end Cut

theorem event_coord {v y : H} {F : ℕ → BorelMultiplier} {u : Lp ℂ 2 ((D).diagonalMeasure v)}
    (hy : Tendsto (fun n => (F n).operator T sa v) atTop (𝓝 y))
    (hu : Tendsto (fun n => (F n).coord ((D).diagonalMeasure v)) atTop (𝓝 u))
    {B : Set ℝ} (hb : MeasurableSet B) :
    ‖event T sa B y‖ ^ 2 = ∫ r in B, ‖u r‖ ^ 2 ∂(D).diagonalMeasure v := by
  rw [← cut_norm hb]
  have h₁ := ((((event T sa B).continuous.tendsto _).comp hy).norm.pow 2)
  have h₂ := ((((cut_continuous hb).tendsto _).comp hu).norm.pow 2)
  refine tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => ?_))
  dsimp only [Function.comp_apply]
  rw [cut_norm hb, event_norm _ _ _ _ hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((F n).coord_ae ((D).diagonalMeasure v))] with r hr
  rw [hr]

theorem unit_coord {v y : H} {F : ℕ → BorelMultiplier} {u : Lp ℂ 2 ((D).diagonalMeasure v)}
    (hy : Tendsto (fun n => (F n).operator T sa v) atTop (𝓝 y))
    (hu : Tendsto (fun n => (F n).coord ((D).diagonalMeasure v)) atTop (𝓝 u))
    (he : ∀ B : Set ℝ, MeasurableSet B → ‖event T sa B y‖ = ‖event T sa B v‖) :
    ∀ᵐ r ∂(D).diagonalMeasure v, ‖u r‖ = 1 := by
  have hi := (Lp.memLp u).norm.integrable_sq
  have heq : (fun r => ‖u r‖ ^ 2) =ᵐ[(D).diagonalMeasure v] (fun _ => (1 : ℝ)) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (integrable_const _)
    intro B hb _
    rw [← event_coord T sa hy hu hb, he B hb, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, diagonalMeasure_apply_eq_norm_sq D _ _ hb,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  filter_upwards [heq] with r hr
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hr.trans (one_pow 2).symm)

theorem exists_phase_on_vector (v y : H) (hy : y ∈ eventSpan T sa v)
    (he : ∀ B : Set ℝ, MeasurableSet B → ‖event T sa B y‖ = ‖event T sa B v‖) :
    ∃ p : BorelMultiplier, (∀ r, ‖p.val r‖ = 1) ∧ p.operator T sa v = y := by
  obtain ⟨F,hF⟩ := approximate T sa v y hy
  obtain ⟨u,hu⟩ := coord_limit T sa hF
  let B := {r | ‖u r‖ = 1}
  let p := B.piecewise u (fun _ => (1 : ℂ))
  have hm := (Lp.stronglyMeasurable u).measurable
  have hb : MeasurableSet B := measurableSet_eq_fun hm.norm measurable_const
  have hp : Measurable p := hm.piecewise hb measurable_const
  have hn (r : ℝ) : ‖p r‖ = 1 := by
    by_cases hr : r ∈ B
    · unfold p
      rw [piecewise_eq_of_mem B _ _ hr]
      exact hr
    · simp [p, hr]
  let g : BorelMultiplier := ⟨p,hp,⟨1,fun r => (hn r).le⟩⟩
  refine ⟨g,hn,?_⟩
  have heq : g.coord ((D).diagonalMeasure v) = u := by
    apply Lp.ext
    refine (g.coord_ae _).trans ?_
    filter_upwards [unit_coord T sa hF hu he] with r hr
    change p r = u r
    unfold p
    rw [piecewise_eq_of_mem B _ _ (show r ∈ B from hr)]
  apply tendsto_nhds_unique _ hF
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [← isometry, heq] using
    tendsto_iff_dist_tendsto_zero.mp hu

end BorelMultiplier
end QM.WaveOperators.Channel
