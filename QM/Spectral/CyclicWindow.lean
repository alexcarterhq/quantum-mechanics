module

public import QM.Spectral.CyclicCutoff
public import QM.Spectral.CyclicMeasure

/-!
# Cyclic spaces and the small-window estimate
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set WOTSpectralMeasure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- Reversing a cyclic approximation is possible away from an event with
small weight for w. Both the weight and the inverse error are quantified. -/
theorem eventSpan_window (v : H) {w : H} (hw : w ∈ eventSpan T sa v)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ A : Set ℝ, MeasurableSet A ∧ ‖event T sa A w‖ ≤ δ^2 + δ * ‖v‖ ∧
      ∃ y ∈ eventSpan T sa w, ‖v - event T sa A v - y‖ ≤ δ := by
  obtain ⟨f,hf,hb,hfv⟩ := eventSpan_approximate T sa v hw (pow_pos hd 2)
  let x := (resolution T sa).boundedIntegral f hf hb v
  let A := {r | ‖f r‖ < δ}
  have h : ‖x - w‖ ≤ δ ^ 2 := hfv.le
  refine ⟨A,measurableSet_lt hf.norm measurable_const,?_,?_⟩
  · have h' : ‖event T sa A w - event T sa A x‖ ≤ δ^2 := by
      rw [norm_sub_rev,← map_sub]
      exact (norm_event_le T sa A (x-w)).trans h
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add h' (boundedIntegral_small_event T sa hf hb hd v))
  · obtain ⟨g,hg,hbg,he⟩ := boundedIntegral_cutoff T sa hf hb hd
    refine ⟨_,eventSpan_integral T sa w hg ⟨_,hbg⟩,?_⟩
    rw [← he v,← map_sub]
    calc
      _ ≤ δ⁻¹ * ‖x - w‖ :=
        boundedIntegral_estimate T sa hg (inv_pos.mpr hd).le hbg (x-w)
      _ ≤ δ⁻¹ * δ^2 := mul_le_mul_of_nonneg_left h (inv_pos.mpr hd).le
      _ = δ := by rw [sq,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]

theorem eventSpan_inner_estimate (v w z y : H) (hy : y ∈ eventSpan T sa w)
    (ho : z ∈ (eventSpan T sa w)ᗮ) (A : Set ℝ) {δ : ℝ}
    (he : ‖v - event T sa A v - y‖ ≤ δ) :
    ‖⟪z,v⟫_ℂ‖ ≤ ‖event T sa A z‖ * ‖v‖ + ‖z‖ * δ := by
  have h0 := (Submodule.mem_orthogonal' _ _).mp ho y hy
  have hp := (event_projection T sa A).isSelfAdjoint.star_eq
  have hm : ⟪event T sa A z,v⟫_ℂ = ⟪z,event T sa A v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hp]
  have hh : ⟪z,v⟫_ℂ = ⟪event T sa A z,v⟫_ℂ + ⟪z,v - event T sa A v - y⟫_ℂ := by
    rw [hm,inner_sub_right,inner_sub_right,h0,sub_zero,add_sub_cancel]
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))

/-- Absolute continuity lets us discard the exceptional windows for z too. -/
theorem eventSpan_inner_zero (v w z : H) (hw : w ∈ eventSpan T sa v)
    (hac : (resolution T sa).diagonalMeasure z ≪ (resolution T sa).diagonalMeasure w)
    (ho : z ∈ (eventSpan T sa w)ᗮ) : ⟪z,v⟫_ℂ = 0 := by
  let d (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA hbound y hy herr using fun n => eventSpan_window T sa v hw (hd n)
  have ht' : Tendsto (fun n => d n ^ 2 + d n * ‖v‖) atTop (𝓝 0) := by
    simpa using (ht.pow 2).add (ht.mul_const ‖v‖)
  have hw' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun n => norm_nonneg (event T sa (A n) w)) hbound
  have hz := event_small T sa hA hac hw'
  apply norm_le_zero_iff.mp
  have hh := (hz.mul_const ‖v‖).add (ht.const_mul ‖z‖)
  rw [zero_mul,mul_zero,zero_add] at hh
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hh (Eventually.of_forall
    (fun n => eventSpan_inner_estimate T sa v w z (y n) (hy n) ho (A n) (herr n)))

end QM.Spectral
