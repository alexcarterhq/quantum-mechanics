module

public import QM.Spectral.Bands

/-!
# Variational inequalities from an open spectral gap

The residual controls the position of a Rayleigh quotient in a gap.
Equality is characterized by concentration on the two endpoints. For
an isolated ground energy we also bound the excited-state probability.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- Rayleigh quotient written for unit vectors. -/
def meanEnergy (x : T.domain) : ℝ := (⟪(x : H), T x⟫_ℂ).re

/-- Squared residual at the mean, equal to the variance in a unit state. -/
def varianceEnergy (x : T.domain) : ℝ :=
  ‖T x - (meanEnergy T x : ℂ) • (x : H)‖ ^ 2

variable (x : T.domain) (hx : ‖(x : H)‖ = 1)

include sa hx in
theorem quadratic_identity (A B : ℝ) :
    Integrable (fun r : ℝ => (r - A) * (r - B)) (energyLaw T sa x hx : Measure ℝ) ∧
    (∫ r, (r - A) * (r - B) ∂(energyLaw T sa x hx : Measure ℝ)) =
      varianceEnergy T x + (meanEnergy T x - A) * (meanEnergy T x - B) := by
  let μ : Measure ℝ := energyLaw T sa x hx
  let m := meanEnergy T x
  have hp : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (energyLaw T sa x hx : Measure ℝ))
  have hm : (∫ r, r ∂μ) = m := first_moment T sa x hx
  have h1 : Integrable (fun r : ℝ => r) μ := (square_integrable T sa x hx).integrable (by norm_num)
  have h2 : Integrable (fun r : ℝ => (r - m)^2) μ := residual_integrable T sa x m
  have he : ∀ r : ℝ, (r - A) * (r - B) =
      (r - m)^2 + (2*m-A-B) * r + (A*B-m^2) := by intro r; ring
  have ha : Integrable (fun r : ℝ => (r - m)^2 + (2*m-A-B)*r) μ := h2.add (h1.const_mul (2*m-A-B))
  constructor
  · simp_rw [he]
    exact ha.add (integrable_const _)
  conv_lhs => enter [2, r]; rw [he]
  change (∫ r, (r - m)^2 + (2*m-A-B) * r + (A*B-m^2) ∂μ) =
    varianceEnergy T x + (m - A) * (m - B)
  have hv : (∫ r, (r - m)^2 ∂μ) = varianceEnergy T x := residual_norm T sa x hx m
  rw [integral_add ha (integrable_const (A*B-m^2)), integral_add h2 (h1.const_mul (2*m-A-B)),
    integral_const_mul, hm, hv, integral_const]
  simp only [probReal_univ, one_smul]
  ring

variable {A B : ℝ}

include sa hx in
theorem gap_variance (hab : A ≤ B) (hg : ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → r ≤ A ∨ B ≤ r) :
    (meanEnergy T x - A) * (B - meanEnergy T x) ≤ varianceEnergy T x := by
  have hi : 0 ≤ ∫ r, (r - A) * (r - B) ∂(energyLaw T sa x hx : Measure ℝ) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_spectrum T sa x] with r hr
    rcases hg r hr with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hab))
    · exact mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)
  rw [(quadratic_identity T sa x hx A B).2] at hi
  linarith

include sa hx in
/-- Saturation means that the vector has energy only at the two endpoints. -/
theorem gap_variance_eq_iff (hab : A ≤ B)
    (hg : ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → r ≤ A ∨ B ≤ r) :
    (meanEnergy T x - A) * (B - meanEnergy T x) = varianceEnergy T x ↔
      event T sa {A,B} x = (x : H) := by
  have hn : 0 ≤ᵐ[(energyLaw T sa x hx : Measure ℝ)] fun r : ℝ => (r-A)*(r-B) := by
    filter_upwards [ae_spectrum T sa x] with r hr
    rcases hg r hr with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hab))
    · exact mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)
  have h := integral_eq_zero_iff_of_nonneg_ae hn (quadratic_identity T sa x hx A B).1
  rw [(quadratic_identity T sa x hx A B).2] at h
  rw [event_fixed_iff T sa ((measurableSet_singleton B).insert A)]
  have hi : (meanEnergy T x - A) * (B - meanEnergy T x) = varianceEnergy T x ↔
      varianceEnergy T x + (meanEnergy T x - A) * (meanEnergy T x - B) = 0 := by
    constructor <;> intro he <;> linarith
  rw [hi,h]
  change (∀ᵐ r ∂(resolution T sa).diagonalMeasure (x : H), (r-A)*(r-B) = 0) ↔ _
  simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

include sa hx in
/-- Temple's bound for the lower end of a spectral gap. -/
theorem temple (hab : A ≤ B) (hg : ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → r ≤ A ∨ B ≤ r)
    (hm : meanEnergy T x < B) :
    meanEnergy T x - varianceEnergy T x / (B - meanEnergy T x) ≤ A := by
  have h := (le_div_iff₀ (sub_pos.mpr hm)).mpr (gap_variance T sa x hx hab hg)
  linarith

include sa hx in
theorem ground_weight (hg : ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → r = A ∨ B ≤ r) :
    (B-A) * (1 - ‖event T sa {A} x‖ ^ 2) ≤ meanEnergy T x - A := by
  let μ : Measure ℝ := energyLaw T sa x hx
  have hp : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (energyLaw T sa x hx : Measure ℝ))
  have h1 : Integrable (fun r : ℝ => r) μ := (square_integrable T sa x hx).integrable (by norm_num)
  have hm := (measurableSet_singleton A).compl
  have h2 : Integrable (fun r : ℝ => r - A) μ := h1.sub (integrable_const _)
  have hi : ({A}ᶜ : Set ℝ).indicator (fun _ => B-A) ≤ᵐ[μ] fun r => r - A := by
    filter_upwards [ae_spectrum T sa x] with r hr
    by_cases h : r = A
    · simp [h]
    · have hh := (hg r hr).resolve_left h
      rw [Set.indicator_of_mem (show r ∈ ({A}ᶜ : Set ℝ) from h)]
      exact sub_le_sub_right hh A
  have hb := integral_mono_ae ((integrable_const _).indicator hm) h2 hi
  have he : (∫ r, r ∂μ) = meanEnergy T x := first_moment T sa x hx
  have hw : ‖event T sa {A} x‖ ^ 2 = μ.real {A} := event_weight T sa (measurableSet_singleton _) x
  rw [integral_indicator_const _ hm, measureReal_compl (measurableSet_singleton _),
    integral_sub h1 (integrable_const _), he, integral_const, probReal_univ, one_smul, smul_eq_mul,
    mul_comm] at hb
  rw [hw]
  exact hb

include sa hx in
theorem ground_distance (hg : ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → r = A ∨ B ≤ r) :
    (B-A) * ‖(x : H) - event T sa {A} x‖ ^ 2 ≤ meanEnergy T x - A := by
  have h := Projective.weight_add_complement (event_projection T sa {A}) (x : H)
  rw [hx, one_pow] at h
  change ‖event T sa {A} x‖^2 + ‖(x : H) - event T sa {A} x‖^2 = 1 at h
  rw [eq_sub_of_add_eq' h]
  exact ground_weight T sa x hx hg

end QM.Spectral
