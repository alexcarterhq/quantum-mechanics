module

public import QM.Coulomb.AC.Mass
public import QM.Spectral.Intervals

/-!
# The averaged spectral measure above the ionization threshold
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Set
open scoped ENNReal

variable (H : HydrogenAtom 3) (x : X) {c : ℝ}

/-- A half-open interval fits in a ball centered at its right endpoint,
even when its left endpoint lies below the cutoff. -/
theorem restricted_interval (hc : 0 < c) (a b : ℝ) (hab : a < b) :
    (mixture H x).restrict (Ici c) (Ioc a b) ≤
      ENNReal.ofReal (6 / c * ‖x‖^2) * ENNReal.ofReal (b-a) := by
  rw [Measure.restrict_apply' measurableSet_Ici]
  by_cases hbc : c ≤ b
  · have hs : Ioc a b ∩ Ici c ⊆ Metric.ball b (b-a) := by
      rintro z ⟨⟨hz,he⟩,_⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr he)]
      linarith
    apply (measure_mono hs).trans
    apply (mixture_window H ⟨b,b-a,hc.trans_le hbc,sub_pos.mpr hab⟩ x).trans
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 6 / c * ‖x‖^2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hc hbc)
        (sq_nonneg _)) (sub_nonneg.mpr hab.le))
  · have he : Ioc a b ∩ Ici c = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hz => hbc (hz.2.trans hz.1.2))
    rw [he, measure_empty]
    exact zero_le

/-- For a normalized input, 6/c bounds the density on [c,∞). -/
theorem mixture_dominated (hc : 0 < c) :
    (mixture H x).restrict (Ici c) ≤ ENNReal.ofReal (6 / c * ‖x‖ ^ 2) • (volume : Measure ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : mixture H 0 = 0 := by
      ext s hs
      rw [mixture_apply H 0 hs]
      simp [branch_apply, stretch, energyMeasure,
        PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs]
    simp [hz]
  · intro s
    exact Spectral.le_mul_volume_of_Ioc _ (ENNReal.ofReal_pos.mpr
      (by positivity : 0 < 6 / c * ‖x‖ ^ 2)).ne' ENNReal.ofReal_ne_top
        (restricted_interval H x hc) s

theorem mixture_positive :
    (mixture H x).restrict (Ioi 0) ≪ (volume : Measure ℝ) := by
  intro s hs
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hi : s ∩ Ioi (0:ℝ) ⊆ ⋃ n : ℕ, s ∩ Ici (1 / ((n:ℝ)+1)) := by
    rintro r ⟨hr,hp⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < r from hp)
    exact mem_iUnion.mpr ⟨n,hr,hn.le⟩
  apply measure_mono_null hi (measure_iUnion_null _)
  intro n
  rw [← Measure.restrict_apply' measurableSet_Ici]
  exact (Measure.absolutelyContinuous_of_le_smul (mixture_dominated H x (by positivity))) hs

end QM.Coulomb.AC
