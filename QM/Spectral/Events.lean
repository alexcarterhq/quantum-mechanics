module

public import QM.Energy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Energy filters for arbitrary self-adjoint operators

Projection onto a Borel event restricts the spectral measure, even for
vectors outside the generator domain. In particular the sharp-energy
projection has precisely the eigenspace as its range.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

theorem event_mul {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    event T sa s * event T sa t = event T sa (s ∩ t) := by
  unfold event
  rw [← ContinuousLinearMapWOT.toCLM_mul, WOTSpectralMeasure.comp_eq_of_inter _ hs ht]

/-- Born weights before dividing by a possibly vanishing branch probability. -/
theorem diagonal_event {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    (resolution T sa).diagonalMeasure (event T sa s x) =
      ((resolution T sa).diagonalMeasure x).restrict s := by
  ext t ht
  rw [Measure.restrict_apply ht, WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ ht,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ (ht.inter hs)]
  change ENNReal.ofReal (‖(event T sa t * event T sa s) x‖ ^ 2) =
    ENNReal.ofReal (‖event T sa (t ∩ s) x‖ ^ 2)
  rw [event_mul T sa ht hs]

theorem diagonal_zero_iff {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    (resolution T sa).diagonalMeasure x s = 0 ↔ event T sa s x = 0 := by
  rw [WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs, ENNReal.ofReal_eq_zero]
  change ‖event T sa s x‖ ^ 2 ≤ 0 ↔ _
  exact ⟨fun h => norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))),
    fun h => by simp [h]⟩

/-- The state passes the filter unchanged exactly when its entire spectral
measure is concentrated on the event. No normalization is needed. -/
theorem event_fixed_iff {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    event T sa s x = x ↔ ∀ᵐ r ∂(resolution T sa).diagonalMeasure x, r ∈ s := by
  constructor
  · intro hx
    have he := diagonal_event T sa hs x
    rw [hx] at he
    exact he.symm ▸ (ae_restrict_mem (μ := (resolution T sa).diagonalMeasure x) hs)
  · intro h
    have hm := congrArg (fun μ : Measure ℝ => μ Set.univ) (Measure.restrict_eq_self_of_ae_mem h)
    rw [Measure.restrict_apply_univ, WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
      WOTSpectralMeasure.diagonalMeasure_univ] at hm
    have hw : Projective.weight (event T sa s) x = ‖x‖^2 :=
      (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hm
    have hc := Projective.weight_add_complement (event_projection T sa s) x
    rw [hw, add_eq_left, Projective.weight_zero_iff] at hc
    change x - event T sa s x = 0 at hc
    exact (sub_eq_zero.mp hc).symm

theorem event_selected_law {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x : H) (hx : ‖x‖ = 1) (hp : 0 < Projective.weight (event T sa s) x) :
    (energyLaw T sa (Projective.select (event T sa s) x hp)
      (Projective.select_normalized _ _ _) : Measure ℝ).real t =
      (energyLaw T sa x hx : Measure ℝ).real (t ∩ s) /
        (energyLaw T sa x hx : Measure ℝ).real s := by
  rw [energyLaw_event T sa _ _ ht, Projective.conditional,
    energyLaw_event T sa _ _ (ht.inter hs), energyLaw_event T sa _ _ hs,
    ← event_mul T sa ht hs]
  rfl

/-- A sharp energy outcome for a unit vector. -/
theorem fixed_singleton_unit (x : H) (hx : ‖x‖ = 1) (E : ℝ) :
    event T sa {E} x = x ↔ ∃ h : x ∈ T.domain, T ⟨x,h⟩ = (E : ℂ) • x := by
  rw [← law_dirac_iff T sa x hx E]
  constructor
  · intro h
    have hh := (event_fixed_iff T sa (measurableSet_singleton E) x).mp h
    have he := Measure.restrict_eq_self_of_ae_mem hh
    have he' := congrArg (fun μ : Measure ℝ => μ Set.univ) he
    rw [Measure.restrict_apply_univ, WOTSpectralMeasure.diagonalMeasure_univ,
      hx, one_pow, ENNReal.ofReal_one] at he'
    rw [Measure.restrict_singleton, he', one_smul] at he
    exact he.symm
  · intro h
    apply (Projective.certain_iff (event_projection T sa _) hx).mp
    rw [← energyLaw_event T sa x hx (measurableSet_singleton E), h, Measure.real_def,
      Measure.dirac_apply_of_mem (Set.mem_singleton E), ENNReal.toReal_one]

/-- The range of the singleton filter equals the full eigenspace, including
the zero vector. -/
theorem fixed_singleton (x : H) (E : ℝ) :
    event T sa {E} x = x ↔ ∃ h : x ∈ T.domain, T ⟨x,h⟩ = (E : ℂ) • x := by
  by_cases hz : x = 0
  · subst x
    exact iff_of_true (map_zero _) ⟨zero_mem _, by rw [smul_zero]; exact LinearPMap.map_zero _⟩
  let c : ℂ := (↑‖x‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hy : ‖c • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hz
  have he := fixed_singleton_unit T sa _ hy E
  rw [map_smul, smul_right_inj hc] at he
  rw [he]
  constructor
  · rintro ⟨hd,h⟩
    have hx := (T.domain.smul_mem_iff hc).mp hd
    refine ⟨hx, ?_⟩
    change T (c • (⟨x,hx⟩ : T.domain)) = _ at h
    rwa [LinearPMap.map_smul, smul_comm (E : ℂ) c, smul_right_inj hc] at h
  · rintro ⟨hd,h⟩
    refine ⟨T.domain.smul_mem c hd, ?_⟩
    change T (c • (⟨x,hd⟩ : T.domain)) = _
    rw [LinearPMap.map_smul, h, smul_comm]

theorem singleton_eigen (x : H) (E : ℝ) :
    ∃ h : event T sa {E} x ∈ T.domain, T ⟨_,h⟩ = (E : ℂ) • event T sa {E} x :=
  (fixed_singleton T sa _ E).mp (Projective.project_twice (event_projection T sa _) x)

theorem event_eq_zero_of_not_eigenvalue (E : ℝ) (hE : (E : ℂ) ∉ T.pointSpectrum) :
    event T sa {E} = 0 := by
  ext x
  change event T sa {E} x = 0
  by_contra hn
  obtain ⟨h,he⟩ := singleton_eigen T sa x E
  exact hE (LinearPMap.IsEigenvector.mem_pointSpectrum (T := T) (x := ⟨_,h⟩) ⟨he,hn⟩)

end QM.Spectral
