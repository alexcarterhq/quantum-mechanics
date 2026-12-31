module

public import QM.WaveOperators.Free

/-!
# Position detection in Euclidean space

The restriction to a measurable event is an orthogonal projection.
Its squared norm agrees with the Born measure of the event. No choice
of a pointwise representative survives in this probability.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics
open scoped ENNReal InnerProductSpace

namespace QM.WaveOperators

variable {n : ℕ} {s : Set (Space n)}

/-- The finite position or frequency measure in the representation of `u`. -/
def density (u : SpaceDHilbertSpace n) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (‖u x‖ ^ 2))

instance density_finite (u : SpaceDHilbertSpace n) : IsFiniteMeasure (density u) :=
  isFiniteMeasure_withDensity_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).2

theorem density_real (u : SpaceDHilbertSpace n) (hs : MeasurableSet s) :
    (density u).real s = ∫ x in s, ‖u x‖ ^ 2 := by
  rw [Measure.real, density, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg ‖u x‖)
    ((Lp.memLp u).norm.integrable_sq.integrableOn.1)).symm

theorem density_mass (u : SpaceDHilbertSpace n) :
    (density u).real univ = ‖u‖ ^ 2 := by
  rw [density_real u MeasurableSet.univ, setIntegral_univ, Coulomb.l2_norm]

theorem density_probability {u : SpaceDHilbertSpace n} (hu : ‖u‖ = 1) :
    IsProbabilityMeasure (density u) :=
  isProbabilityMeasure_iff_real.mpr (by rw [density_mass, hu, one_pow])

variable (hs : MeasurableSet s)

def detectorState (u : SpaceDHilbertSpace n) : SpaceDHilbertSpace n :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).toLp _

private theorem detectorState_ae (u : SpaceDHilbertSpace n) :
    detectorState hs u =ᵐ[volume] s.indicator u :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).coeFn_toLp

private theorem detectorState_le (u : SpaceDHilbertSpace n) : ‖detectorState hs u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [detectorState_ae hs u] with x hx
  by_cases h : x ∈ s <;> simp [hx, h]

def detectorLinear : SpaceDHilbertSpace n →ₗ[ℂ] SpaceDHilbertSpace n where
  toFun := detectorState hs
  map_add' u v := by
    apply Lp.ext
    filter_upwards [detectorState_ae hs (u + v), Lp.coeFn_add u v,
      Lp.coeFn_add (detectorState hs u) (detectorState hs v), detectorState_ae hs u,
      detectorState_ae hs v] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.add_apply, h₄, h₅]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h₂, Pi.add_apply]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [detectorState_ae hs (c • u), Lp.coeFn_smul c u,
      Lp.coeFn_smul c (detectorState hs u), detectorState_ae hs u] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₄]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, h₂, Pi.smul_apply]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

/-- The position event as a bounded operator. -/
def detector : SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  (detectorLinear hs).mkContinuous 1 (fun u => by rw [one_mul]; exact detectorState_le hs u)

theorem detector_ae (u : SpaceDHilbertSpace n) :
    detector hs u =ᵐ[volume] s.indicator u := detectorState_ae hs _

theorem detector_le (u : SpaceDHilbertSpace n) : ‖detector hs u‖ ≤ ‖u‖ :=
  detectorState_le hs _

theorem detector_projection : IsStarProjection (detector hs) := by
  constructor
  · change detector hs * detector hs = detector hs
    apply ContinuousLinearMap.ext
    intro u
    change detector hs (detector hs u) = detector hs u
    apply Lp.ext
    filter_upwards [detector_ae hs (detector hs u), detector_ae hs u] with x h₁ h₂
    by_cases hx : x ∈ s <;> simp [h₁, h₂, hx]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪detector hs u, v⟫_ℂ = ⟪u, detector hs v⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [detector_ae hs u, detector_ae hs v] with x h₁ h₂
    by_cases hx : x ∈ s <;> simp [h₁, h₂, hx]

theorem detector_weight (u : SpaceDHilbertSpace n) :
    ‖detector hs u‖ ^ 2 = (density u).real s := by
  rw [density_real u hs, Coulomb.l2_norm, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [detector_ae hs u] with x hx
  by_cases h : x ∈ s <;> simp [hx, h]

include hs in
/-- A spatially uniform amplitude estimate controls the probability of
detection on any event of finite Lebesgue measure. -/
theorem density_le (hfin : volume s ≠ ∞) (u : SpaceDHilbertSpace n)
    {M : ℝ} (hb : ∀ᵐ x ∂volume, ‖u x‖ ≤ M) :
    (density u).real s ≤ volume.real s * M ^ 2 := by
  rw [density_real u hs, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae ((Lp.memLp u).norm.integrable_sq.integrableOn)
    (integrableOn_const hfin) ?_
  filter_upwards [hb] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

end QM.WaveOperators
