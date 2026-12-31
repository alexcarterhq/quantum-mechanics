module

public import QM.Coulomb.Ionization

/-!
# Dynamical characterization of the bound and continuous subspaces
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open WaveOperators Metric
local notation "X" => SpaceDHilbertSpace 3
variable (H : HydrogenAtom 3) (x : X)

theorem local_escape_iff :
    (∀ E : Set (Space 3), MeasurableSet E → Bornology.IsBounded E →
      Tendsto (fun t => (density (propagator H t x)).real E) (cocompact ℝ) (𝓝 0)) ↔
      boundFilter H x = 0 := by
  constructor
  · intro h
    have hz (R : ℝ) : (density (boundFilter H x)).real (ball 0 R) = 0 :=
      tendsto_nhds_unique
        (local_return_probability H x (E := ball 0 R) measurableSet_ball isBounded_ball)
        ((h _ measurableSet_ball isBounded_ball).comp
          ((lateTime_tendsto H).mono_right atTop_le_cocompact))
    have ht := mass_exhaustion (boundFilter H x)
    simp only [hz] at ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique ht tendsto_const_nhds))
  · intro hb E hE he
    have hi := filter_decomposition H x
    rw [hb,zero_add] at hi
    simpa only [hi] using escape_probability H x hE he

theorem confinement_iff :
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t : ℝ,
      (density (propagator H t x)).real (ball 0 R)ᶜ < ε) ↔ boundFilter H x = x := by
  constructor
  · intro h
    rw [bound_iff_no_continuum]
    by_contra hn
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
    obtain ⟨R,hR⟩ := h _ (half_pos hp)
    have hl := (ionization_probability H x).eventually (lt_mem_nhds (half_lt_self hp))
    obtain ⟨r,hr,ht⟩ := ((eventually_ge_atTop R).and (eventually_curry_iff.mp hl)).exists
    obtain ⟨t,ht⟩ := ht.exists
    exact (lt_irrefl _ (ht.trans_le ((measureReal_mono
      (Set.compl_subset_compl.mpr (ball_subset_ball hr))).trans (hR t).le)))
  · intro hb ε hε
    have ht := bound_tight H x (Real.sqrt_pos.mpr hε)
    rw [hb] at ht
    obtain ⟨R,hR⟩ := ht.exists
    refine ⟨R,fun t => ?_⟩
    have h := pow_lt_pow_left₀ (hR t) (norm_nonneg _) (by decide : 2 ≠ 0)
    rwa [outside,detector_weight,Real.sq_sqrt hε.le] at h

theorem vector_recurrence_iff :
    (∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, T < t ∧ ‖propagator H t x - x‖ < ε) ↔
      boundFilter H x = x := by
  constructor
  · intro h
    apply (ray_recurrence_iff H x).mp
    intro T ε hε
    obtain ⟨t,ht,hx⟩ := h T ε hε
    exact ⟨t, ht, 1, norm_one, by simpa only [one_smul] using hx⟩
  · intro hb T ε hε
    have ht := late_bound_return H x
    rw [hb] at ht
    obtain ⟨N,hn,he⟩ := (((lateTime_tendsto H).eventually (eventually_gt_atTop T)).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (gt_mem_nhds hε))).exists
    exact ⟨_,hn,he⟩

/-- Reversing the order of the limits always gives zero irrespective
of the spectral type. -/
theorem radius_first :
    Tendsto (fun p : ℝ × ℝ => (density (propagator H p.1 x)).real (ball 0 p.2)ᶜ)
      ((cocompact ℝ).curry atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards with t
  have hl := (outside_tendsto (propagator H t x)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hl
  simpa only [outside,detector_weight] using Metric.tendsto_nhds.mp hl ε hε

end QM.Coulomb
