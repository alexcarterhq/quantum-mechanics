module

public import QM.Coulomb.AC.Average
public import QM.Coulomb.Measurement
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Energy measures averaged over real dilations
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Set PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped ENNReal

theorem dilation_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : X) :
    dilation a (dilation b x) = dilation (a*b) x := by
  apply Lp.ext
  filter_upwards [dilation_ae ha (dilation b x), dilation_ae (mul_pos ha hb) x,
    (Measure.quasiMeasurePreserving_smul volume ha.ne').ae_eq_comp (dilation_ae hb x)]
    with q h₁ h₂ h₃
  rw [h₁,h₂, mul_comm a b, mul_smul]
  exact h₃

theorem dilation_right {a : ℝ} (ha : 0 < a) (x : X) :
    Tendsto (fun r => dilation r x) (𝓝[>] a) (𝓝 (dilation a x)) := by
  have h : Tendsto (fun r => r / a) (𝓝[>] a) (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [ha.ne'] using (show Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds).div_const a
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (one_lt_div ha).mpr hr
  apply ((dilation_limit (dilation a x)).comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (dilation_mul (div_pos (ha.trans hr) ha) ha x).trans
    (by rw [div_mul_cancel₀ _ ha.ne'])

/-- Extending the integrand constantly below scale one avoids assumptions
about dilations at zero. -/
def stretch (x : X) (r : ℝ) := dilation (max r 1) x

theorem stretch_right (x : X) : IsRightContinuous (stretch x) := by
  intro a
  by_cases ha : 1 ≤ a
  · change Tendsto _ _ (𝓝 (dilation (max a 1) x))
    rw [max_eq_left ha]
    apply (dilation_right (zero_lt_one.trans_le ha) x).congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    simp only [stretch, max_eq_left (ha.trans (le_of_lt hb))]
  · have ha' := lt_of_not_ge ha
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha')] with b hb
    simp only [stretch, max_eq_right ha'.le, max_eq_right (le_of_lt hb)]

variable (H : HydrogenAtom 3) (x : X)

def branch (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (weight r) • energyMeasure H (stretch x r)

theorem branch_apply (r : ℝ) (s : Set ℝ) :
    branch H x r s = ENNReal.ofReal (weight r) * energyMeasure H (stretch x r) s := rfl

theorem branch_measurable : Measurable (branch H x) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [branch_apply, energyMeasure, WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs]
  change Measurable fun r => ENNReal.ofReal (weight r) * ENNReal.ofReal
    (‖energyFilter H s (stretch x r)‖ ^ 2)
  have h : IsRightContinuous (fun r => ‖energyFilter H s (stretch x r)‖ ^ 2) :=
    fun a => (((energyFilter H s).continuous.tendsto _).comp (stretch_right x a)).norm.pow 2
  exact (Measurable.ennreal_ofReal (by unfold weight; fun_prop)).mul h.measurable.ennreal_ofReal

/-- A finite mixture, supported on real scales between 1 and 9/8. -/
def mixture : Measure ℝ :=
  (volume.restrict (Ioc (1:ℝ) (9/8))).bind (branch H x)

theorem mixture_apply {s : Set ℝ} (hs : MeasurableSet s) :
    mixture H x s = ∫⁻ r in Ioc (1:ℝ) (9/8), branch H x r s :=
  Measure.bind_apply hs (branch_measurable H x).aemeasurable

end QM.Coulomb.AC
