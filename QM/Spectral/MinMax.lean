module

public import QM.Spectral.Gap

/-!
# Variational principle with multiplicities

For a self-adjoint operator, compare the ranks of the projections
strictly below E and through E. If the index k is between these ranks,
the sharp upper bound achievable on a k-dimensional trial space is E.
Throughout, the vectors belong to the operator domain.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem mean_le_of_band (x : T.domain) (hx : ‖x.val‖ = 1) {E : ℝ}
    (hs : x.val ∈ band T sa (Set.Iic E)) : meanEnergy T x ≤ E := by
  let μ : Measure ℝ := energyLaw T sa x hx
  have hp : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (energyLaw T sa x hx : Measure ℝ))
  have hi : Integrable (fun r : ℝ => r) μ := (square_integrable T sa x hx).integrable (by norm_num)
  have h := integral_mono_ae hi (integrable_const E) ((mem_band T sa measurableSet_Iic x).mp hs)
  have he : (∫ r, r ∂μ) = meanEnergy T x := first_moment T sa x hx
  rwa [he, integral_const, probReal_univ, one_smul] at h

theorem le_mean_of_event_zero (x : T.domain) (hx : ‖x.val‖ = 1) {E : ℝ}
    (hz : event T sa (Set.Iio E) x = 0) : E ≤ meanEnergy T x := by
  let μ : Measure ℝ := energyLaw T sa x hx
  have hp : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (energyLaw T sa x hx : Measure ℝ))
  have hi : Integrable (fun r : ℝ => r) μ := (square_integrable T sa x hx).integrable (by norm_num)
  have ha : ∀ᵐ r ∂μ, E ≤ r :=
    (measure_eq_zero_iff_ae_notMem.mp ((diagonal_zero_iff T sa measurableSet_Iio x).mpr hz)).mono
      fun _ hr => le_of_not_gt hr
  have h := integral_mono_ae (integrable_const E) hi ha
  have he : (∫ r, r ∂μ) = meanEnergy T x := first_moment T sa x hx
  rwa [he, integral_const, probReal_univ, one_smul] at h

/-- A trial space of dimension larger than the strict counting function
contains a unit vector with expectation at least E. -/
theorem trial_lower (E : ℝ) [FiniteDimensional ℂ (band T sa (Set.Iio E))]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (hdom : V ≤ T.domain)
    (hr : Module.finrank ℂ (band T sa (Set.Iio E)) < Module.finrank ℂ V) :
    ∃ x : T.domain, x.val ∈ V ∧ ‖x.val‖ = 1 ∧ E ≤ meanEnergy T x := by
  let f : V →ₗ[ℂ] band T sa (Set.Iio E) :=
    (event T sa (Set.Iio E)).toLinearMap.rangeRestrict.domRestrict V
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hr)
  let w : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hw : ‖w.val‖ = 1 := by
    change ‖w‖ = 1
    simp only [w, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  refine ⟨⟨w,hdom w.property⟩,w.property,hw,le_mean_of_event_zero T sa _ hw ?_⟩
  have hz : f w = 0 := LinearMap.mem_ker.mp (f.ker.smul_mem _ hv)
  exact congrArg Subtype.val hz

omit [CompleteSpace H] in
theorem subspace_of_dimension (V : Submodule ℂ H) [FiniteDimensional ℂ V] {k : ℕ}
    (hk : k ≤ Module.finrank ℂ V) :
    ∃ W : Submodule ℂ H, W ≤ V ∧ FiniteDimensional ℂ W ∧ Module.finrank ℂ W = k := by
  have h : Module.finrank ℂ (Fin k → ℂ) ≤ Module.finrank ℂ V := by simpa using hk
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let g : (Fin k → ℂ) →ₗ[ℂ] H := V.subtype.comp f
  refine ⟨g.range, ?_, inferInstance, ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact (f v).property
  · have hg : Function.Injective g := V.subtype_injective.comp hf
    rw [LinearMap.finrank_range_of_inj hg]
    simp

/-- b is a uniform upper bound on the unit vectors of some k-plane. -/
def trialBounds (k : ℕ) : Set ℝ :=
  {b | ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ Module.finrank ℂ V = k ∧
    V ≤ T.domain ∧ ∀ x : T.domain, x.val ∈ V → ‖x.val‖ = 1 → meanEnergy T x ≤ b}

theorem minmax (E : ℝ) [FiniteDimensional ℂ (band T sa (Set.Iio E))]
    [FiniteDimensional ℂ (band T sa (Set.Iic E))]
    (hdom : band T sa (Set.Iic E) ≤ T.domain) {k : ℕ}
    (hlo : Module.finrank ℂ (band T sa (Set.Iio E)) < k)
    (hhi : k ≤ Module.finrank ℂ (band T sa (Set.Iic E))) :
    IsLeast (trialBounds T k) E := by
  constructor
  · obtain ⟨V,hv,hfin,hr⟩ := subspace_of_dimension _ hhi
    exact ⟨V,hfin,hr,hv.trans hdom,fun x hx hn => mean_le_of_band T sa x hn (hv hx)⟩
  · rintro b ⟨V,hfin,hr,hd,hb⟩
    obtain ⟨x,hv,hn,hle⟩ := trial_lower T sa E V hd (by rw [hr]; exact hlo)
    exact hle.trans (hb x hv hn)

end QM.Spectral
