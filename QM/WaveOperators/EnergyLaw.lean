module

public import QM.WaveOperators.Detection
public import QM.WaveOperators.ShortRange
public import QM.Spectral.Events
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy distributions of scattering states

The free spectral law is the pushforward of the Fourier density by the
kinetic energy. Polar integration proves absolute continuity with respect
to Lebesgue measure in every positive dimension. The wave operators
transport this law to the interacting scattering subspaces.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace
open scoped InnerProductSpace ENNReal

namespace QM.WaveOperators

variable {n : ℕ}

/-- In any positive dimension the radial variable pulls Lebesgue-null
sets in the positive half-line back to null sets. The origin is harmless. -/
private theorem ae_radius [Nontrivial (Space n)] {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), p r) :
    ∀ᵐ ξ : Space n ∂volume, p ‖ξ‖ := by
  classical
  let f := fun r => if p r then (0 : ℝ) else 1
  let N := Module.finrank ℝ (Space n)
  have hz : (fun r => r ^ (N - 1) • f r) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [hp] with r hr
    simp [f, hr]
  have hi : Integrable (fun ξ : Space n => f ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar volume (f := f)]
    exact (integrable_zero _ _ _).congr hz.symm
  have h₀ : (∫ ξ : Space n, f ‖ξ‖) = 0 := by
    rw [integral_fun_norm_addHaar volume f]
    have he := integral_congr_ae hz
    rw [he]
    simp
  have hpos : 0 ≤ fun ξ : Space n => f ‖ξ‖ := by
    intro ξ
    by_cases he : p ‖ξ‖ <;> simp [f, he]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hpos hi).mp h₀] with ξ hξ
  by_contra hn
  simp [f, hn] at hξ

namespace Particle

variable (P : Particle)

theorem energy_map (u : SpaceDHilbertSpace n) :
    (Spectral.resolution (P.free n) (P.free_selfAdjoint n)).diagonalMeasure u =
      (density (fourierUnitary n u)).map P.energy := by
  apply Measure.ext_of_charFun
  funext t
  rw [Symmetry.spectral_characteristic _ _ P.h, charFun_apply_real]
  have hi : AEStronglyMeasurable (fun y : ℝ => Complex.exp (t * (y : ℂ) * Complex.I))
      ((density (fourierUnitary n u)).map P.energy) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [integral_map (P.energy_continuous n).measurable.aemeasurable hi,
    ← (fourierUnitary n).inner_map_map, L2.inner_def]
  let v := fourierUnitary n u
  have hm : AEMeasurable (fun ξ => ENNReal.ofReal (‖v ξ‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [density, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [P.free_frequency (-P.h.val * t) u] with ξ hξ
  have hp : phase P.h (-P.h.val * t) (P.energy ξ) =
      Complex.exp (t * (P.energy ξ : ℂ) * Complex.I) := by
    rw [phase, show -(-P.h.val * t) * P.energy ξ / P.h.val = t * P.energy ξ by
      have := P.h.2.ne'
      field_simp, Complex.ofReal_mul]
  change ⟪v ξ, fourierUnitary n ((P.reference n).U (-P.h.val * t) u) ξ⟫_ℂ =
    (ENNReal.ofReal (‖v ξ‖ ^ 2)).toReal • Complex.exp (t * (P.energy ξ : ℂ) * Complex.I)
  rw [hξ, hp, RCLike.inner_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
  change _ * v ξ * (starRingEnd ℂ) (v ξ) = _
  rw [mul_assoc, Complex.mul_conj', Complex.ofReal_pow, mul_comm]

theorem energy_map_ae [Nontrivial (Space n)] :
    (volume : Measure (Space n)).map P.energy ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply (P.energy_continuous n).measurable hs]
  change volume {ξ : Space n | P.scale * ‖ξ‖ ^ 2 ∈ s} = 0
  have he : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P.scale * r ^ 2 ∉ s := by
    let g := fun E : ℝ => Real.sqrt (E / P.scale)
    have hd : DifferentiableOn ℝ g (s ∩ Ioi 0) :=
      (differentiableOn_id.div_const P.scale).sqrt fun E hE =>
        (div_pos (show 0 < E from hE.2) P.scale_pos).ne'
    have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
      (measure_mono_null inter_subset_left hz)
    have hn : ∀ᵐ r ∂volume, r ∉ g '' (s ∩ Ioi 0) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hnull
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with r hr hr' hmem
    have hr₀ : 0 < r := hr
    apply hr'
    exact ⟨_, ⟨hmem, mul_pos P.scale_pos (sq_pos_of_pos hr₀)⟩, by
      rw [show g (P.scale * r ^ 2) = Real.sqrt (P.scale * r ^ 2 / P.scale) from rfl,
        mul_div_cancel_left₀ _ P.scale_pos.ne', Real.sqrt_sq hr₀.le]⟩
  simpa only [not_not] using ae_iff.mp (ae_radius (n := n) he)

theorem free_absolutelyContinuous [Nontrivial (Space n)] (x : SpaceDHilbertSpace n) :
    (Spectral.resolution (P.free n) (P.free_selfAdjoint n)).diagonalMeasure x ≪ volume := by
  rw [P.energy_map x]
  exact ((withDensity_absolutelyContinuous _ _).map
    (P.energy_continuous n).measurable).trans P.energy_map_ae

theorem free_energy_nonnegative (x : SpaceDHilbertSpace n) :
    (Spectral.resolution (P.free n) (P.free_selfAdjoint n)).diagonalMeasure x (Iio 0) = 0 := by
  rw [P.energy_map x, Measure.map_apply (P.energy_continuous n).measurable measurableSet_Iio]
  have he : (P.energy (n := n)) ⁻¹' Iio 0 = ∅ := by
    ext ξ
    simp [not_lt.mpr (P.energy_nonneg ξ)]
  rw [he, measure_empty]

variable (V : Potential) (d : Direction)

/-- Scattering preserves the distribution of the kinetic energy of the free
asymptote, even when the interacting state has infinite energy moments. -/
theorem wave_energy (x : SpaceDHilbertSpace 3) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure
      ((P.wave V d).W x) = (density (fourierUnitary 3 x)).map P.energy :=
  ((P.wave V d).diagonalMeasure x).trans (P.energy_map x)

theorem range_absolutelyContinuous {y : SpaceDHilbertSpace 3} (hy : y ∈ (P.wave V d).range) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure y ≪ volume := by
  obtain ⟨x, rfl⟩ := ((P.wave V d).mem_range _).mp hy
  rw [(P.wave V d).diagonalMeasure]
  exact P.free_absolutelyContinuous x

theorem range_energy_nonnegative {y : SpaceDHilbertSpace 3} (hy : y ∈ (P.wave V d).range) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure y (Iio 0) = 0 := by
  obtain ⟨x, rfl⟩ := ((P.wave V d).mem_range _).mp hy
  rw [(P.wave V d).diagonalMeasure]
  exact P.free_energy_nonnegative x

/-- Any state with its spectral law concentrated on a Lebesgue-null
Borel set is orthogonal to both scattering ranges. -/
theorem singular_orthogonal (x : SpaceDHilbertSpace 3) {s : Set ℝ}
    (hs : MeasurableSet s) (hz : volume s = 0)
    (hx : ∀ᵐ E ∂(Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure x,
      E ∈ s) : x ∈ (P.wave V d).rangeᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  let Q := Spectral.event (P.total V) (P.total_selfAdjoint V) s
  have hQ : IsStarProjection Q := Spectral.event_projection _ _ _
  have he : Q x = x := (Spectral.event_fixed_iff _ _ hs x).mpr hx
  have h0 : Q y = 0 := (Spectral.diagonal_zero_iff _ _ hs y).mp
    (P.range_absolutelyContinuous V d hy hz)
  rw [← he, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hQ.isSelfAdjoint.star_eq, h0, inner_zero_left]

theorem eigen_orthogonal (x : (P.total V).domain) (E : ℝ)
    (hx : P.total V x = (E : ℂ) • (x : SpaceDHilbertSpace 3)) :
    (x : SpaceDHilbertSpace 3) ∈ (P.wave V d).rangeᗮ :=
  P.singular_orthogonal V d x (measurableSet_singleton E) (measure_singleton E)
    ((Spectral.event_fixed_iff _ _ (measurableSet_singleton E) _).mp
      ((Spectral.fixed_singleton _ _ _ E).mpr ⟨x.2, hx⟩))

end Particle
end QM.WaveOperators
