module

public import QM.Coulomb.AC.Domination

/-!
# Absolute continuity for positive Coulomb energies
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Set
open scoped ENNReal

variable (H : HydrogenAtom 3) (x : X)

/-- No Borel event of positive weight can vanish in the whole average.
The dilation tends strongly to the identity from inside the interval. -/
theorem energy_dominated : energyMeasure H x ≪ mixture H x := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  rw [mixture_apply H x hs] at hzero
  have hm : Measurable (fun r => branch H x r s) :=
    (Measure.measurable_coe hs).comp (branch_measurable H x)
  have hz := (lintegral_eq_zero_iff hm).mp hzero
  rw [energyMeasure, Spectral.diagonal_zero_iff _ _ hs]
  change energyFilter H s x = 0
  by_contra hn
  have ht : Tendsto (fun r => energyFilter H s (dilation r x)) (𝓝[>] 1) (𝓝 (energyFilter H s x)) :=
    ((energyFilter H s).continuous.tendsto x).comp (dilation_limit x)
  have hev : ∀ᶠ r in 𝓝[>] (1:ℝ), energyFilter H s (dilation r x) ≠ 0 :=
    ht.eventually (isOpen_ne.mem_nhds hn)
  obtain ⟨u,hu,hub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let b := min u (9/8)
  have hb : 1 < b := lt_min hu (by norm_num)
  have hz' : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc (1:ℝ) (9/8) → branch H x r s = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp hz
  have hn' : volume (Ioo 1 b) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hz')
    intro r hr h
    have hr' : r ∈ Ioo (1:ℝ) (9/8) := ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
    have h0 := h (show r ∈ Ioc (1:ℝ) (9/8) from ⟨hr'.1,hr'.2.le⟩)
    rw [branch_apply, stretch, max_eq_left hr.1.le,
      mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr (weight_pos hr')).ne',
      energyMeasure, Spectral.diagonal_zero_iff _ _ hs] at h0
    exact hub ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ h0
  rw [Real.volume_Ioo] at hn'
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne' hn'

/-- Absolute continuity on the entire positive half-line, for any sign
or strength of the real Coulomb coupling. -/
theorem positive_absolute_continuity :
    (energyMeasure H x).restrict (Ioi 0) ≪ (volume : Measure ℝ) := by
  intro s h
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have ha := mixture_positive H x h
  rw [Measure.restrict_apply' measurableSet_Ioi] at ha
  exact energy_dominated H x ha

end QM.Coulomb.AC
