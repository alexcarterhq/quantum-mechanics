module

public import QM.WaveOperators.DollardPrediction

/-!
# The bound-state atom in the asymptotic velocity distribution

Without an aperture, the bound contribution accumulates at zero
velocity. A finite-time position readout assigns no mass to this
singleton. Consequently setwise convergence holds exactly for states
having no negative-energy part.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Metric QM.Coulomb
open scoped Topology InnerProductSpace ENNReal

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction) (x : H)
local notation "P" => particle A

/-- Physical position divided by signed observation time. -/
def flightMeasure (t : ℝ) : Measure (Space 3) :=
  (density (propagator A (d.time t) x)).map (fun q => (d.time t)⁻¹ • q)

/-- Continuum velocities together with the bound-state point mass. -/
def terminalMeasure : Measure (Space 3) :=
  (P).velocityLaw (back A d x) +
    ENNReal.ofReal (‖boundFilter A x‖ ^ 2) • Measure.dirac 0

instance flightMeasure_finite (t : ℝ) : IsFiniteMeasure (flightMeasure A d x t) := by
  unfold flightMeasure
  infer_instance

instance terminalMeasure_finite : IsFiniteMeasure (terminalMeasure A d x) := by
  have : IsFiniteMeasure ((P).velocityLaw (back A d x)) := by
    unfold Particle.velocityLaw
    infer_instance
  refine ⟨?_⟩
  rw [terminalMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩

variable {E : Set (Space 3)}

theorem flightMeasure_real (t : ℝ) (hE : MeasurableSet E) :
    (flightMeasure A d x t).real E =
      (density (propagator A (d.time t) x)).real (flightEvent (d.time t) E) := by
  rw [flightMeasure, Measure.real, Measure.map_apply (by fun_prop) hE]
  rfl

theorem terminalMeasure_mem (h : (0 : Space 3) ∈ E) :
    (terminalMeasure A d x).real E =
      ((P).velocityLaw (back A d x)).real E + ‖boundFilter A x‖ ^ 2 := by
  have : IsFiniteMeasure ((P).velocityLaw (back A d x)) := by
    unfold Particle.velocityLaw
    infer_instance
  rw [terminalMeasure, Measure.real, add_apply, smul_apply, Measure.dirac_apply_of_mem h,
    smul_eq_mul, mul_one, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem terminalMeasure_notMem (h : (0 : Space 3) ∉ E) :
    (terminalMeasure A d x).real E = ((P).velocityLaw (back A d x)).real E := by
  rw [terminalMeasure, Measure.real, add_apply, smul_apply,
    Measure.dirac_apply, indicator_of_notMem h, smul_zero, add_zero]
  rfl

theorem flightMeasure_mass (t : ℝ) : (flightMeasure A d x t).real univ = ‖x‖ ^ 2 := by
  rw [flightMeasure_real _ _ _ _ MeasurableSet.univ, flightEvent, preimage_univ,
    density_mass, propagator, Spectral.norm_evolve]

theorem terminalMeasure_mass : (terminalMeasure A d x).real univ = ‖x‖ ^ 2 := by
  rw [terminalMeasure_mem _ _ _ (mem_univ _), velocity_mass, add_comm, filter_weights]

private theorem scaled_zero (u : H) {a : ℝ} (ha : a ≠ 0) :
    (density u).real ((fun q => a • q) ⁻¹' {0}) = 0 := by
  have hs : (fun q : Space 3 => a • q) ⁻¹' {0} = {0} := by
    ext q
    simp [ha]
  rw [hs, density_real _ (measurableSet_singleton _)]
  exact setIntegral_measure_zero _ (measure_singleton _)

theorem flightMeasure_zero {t : ℝ} (ht : 0 < t) :
    (flightMeasure A d x t).real {0} = 0 := by
  rw [flightMeasure_real _ _ _ _ (measurableSet_singleton _)]
  exact scaled_zero _ (inv_ne_zero (d.time_ne ht))

theorem terminalMeasure_zero :
    (terminalMeasure A d x).real {0} = ‖boundFilter A x‖ ^ 2 := by
  rw [terminalMeasure_mem _ _ _ (mem_singleton _), Particle.velocityLaw_real _
    (measurableSet_singleton _), add_eq_right]
  exact scaled_zero _ (P).velocityScale_pos.ne'

/-- The point mass does not appear at any finite nonzero time. -/
theorem setwise_iff :
    (∀ B : Set (Space 3), MeasurableSet B →
      Tendsto (fun t => (flightMeasure A d x t).real B) atTop
        (𝓝 ((terminalMeasure A d x).real B))) ↔ boundFilter A x = 0 := by
  constructor
  · intro h
    have h₀ := h {0} (measurableSet_singleton _)
    rw [terminalMeasure_zero] at h₀
    have hz : Tendsto (fun t => (flightMeasure A d x t).real {0}) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (flightMeasure_zero A d x ht).symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique h₀ hz))
  · intro h B hb
    have hc : x ∈ scatteringSpace A d :=
      (scatteringSpace_eq_ac A d x).mpr ((ac_iff_no_bound A x).mpr h)
    have he : terminalMeasure A d x = (P).velocityLaw (back A d x) := by
      simp [terminalMeasure, h]
    simp only [he, flightMeasure_real _ _ _ _ hb]
    exact flight_in_range A d hc hb

/-- A concrete growing sublinear aperture. -/
theorem sublinear_sqrt :
    Tendsto (fun t : ℝ => Real.sqrt t / t) atTop (𝓝 0) := by
  refine Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [eq_div_iff ht.ne']
  change (Real.sqrt t)⁻¹ * t = Real.sqrt t
  nth_rw 2 [← Real.sq_sqrt ht.le]
  rw [sq, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr ht).ne']

theorem inner_event (h₀ : E ∈ 𝓝 (0 : Space 3)) :
    ∀ᶠ t in atTop, ball 0 (Real.sqrt t) ⊆ flightEvent (d.time t) E := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h₀
  filter_upwards [sublinear_sqrt.eventually (gt_mem_nhds hr), eventually_gt_atTop 0] with t ht h
  rw [← flight_ball d h]
  exact Set.preimage_mono (Subset.trans (ball_subset_ball ht.le) he)

theorem outside_event (h₀ : Eᶜ ∈ 𝓝 (0 : Space 3)) :
    ∀ᶠ t in atTop, gatedEvent (Real.sqrt t) (d.time t) E = flightEvent (d.time t) E := by
  filter_upwards [inner_event d h₀] with t h
  apply inter_eq_self_of_subset_right
  exact fun _ hu hv => (h hv) hu

theorem outside_limit (hE : MeasurableSet E) (h₀ : Eᶜ ∈ 𝓝 (0 : Space 3)) :
    Tendsto (fun t => (flightMeasure A d x t).real E) atTop (𝓝 ((terminalMeasure A d x).real E)) := by
  rw [terminalMeasure_notMem _ _ _ (mem_of_mem_nhds h₀)]
  refine (gated_flight A d x Real.tendsto_sqrt_atTop sublinear_sqrt hE).congr' ?_
  filter_upwards [outside_event d h₀] with t h
  rw [h, flightMeasure_real _ _ _ _ hE]

theorem inside_limit (hE : MeasurableSet E) (h₀ : E ∈ 𝓝 (0 : Space 3)) :
    Tendsto (fun t => (flightMeasure A d x t).real E) atTop (𝓝 ((terminalMeasure A d x).real E)) := by
  have h := (outside_limit A d x hE.compl (by rwa [compl_compl])).const_sub (‖x‖ ^ 2)
  simp only [measureReal_compl hE, flightMeasure_mass, terminalMeasure_mass,
    sub_sub_cancel] at h
  exact h

theorem event_limit (hE : MeasurableSet E) (h₀ : (0 : Space 3) ∉ frontier E) :
    Tendsto (fun t => (flightMeasure A d x t).real E) atTop (𝓝 ((terminalMeasure A d x).real E)) := by
  by_cases h : (0 : Space 3) ∈ closure E
  · exact inside_limit A d x hE (mem_interior_iff_mem_nhds.mp (by
      by_contra hn
      exact h₀ ⟨h,hn⟩))
  · exact outside_limit A d x hE (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h)
      (compl_subset_compl.mpr subset_closure))

theorem flight_limsup (hE : IsClosed E) :
    limsup (fun t => (flightMeasure A d x t).real E) atTop ≤ (terminalMeasure A d x).real E := by
  by_cases h₀ : (0 : Space 3) ∈ E
  · rw [terminalMeasure_mem A d x h₀]
    have h := (gated_flight A d x Real.tendsto_sqrt_atTop sublinear_sqrt hE.measurableSet).add
      (aperture_weight A d x Real.tendsto_sqrt_atTop sublinear_sqrt)
    refine (limsup_le_limsup ?_ ?_ h.isBoundedUnder_le).trans_eq h.limsup_eq
    · filter_upwards with t
      rw [flightMeasure_real _ _ _ _ hE.measurableSet]
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro q hq
      by_cases hi : q ∈ ball (0 : Space 3) (Real.sqrt t)
      · exact Or.inr hi
      · exact Or.inl ⟨hi,hq⟩
    · exact (isBoundedUnder_of ⟨0, fun t => measureReal_nonneg⟩).isCoboundedUnder_le
  · exact (outside_limit A d x hE.measurableSet (hE.isOpen_compl.mem_nhds h₀)).limsup_eq.le

end QM.WaveOperators.Dollard
