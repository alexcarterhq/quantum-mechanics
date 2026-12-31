module

public import QM.WaveOperators.AngleLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From an angular law to the conjugate translation

For a fixed axis, an energy and a direction cosine determine the
translation character. Hence equality of the angular statistics for all
inputs forces an energy-conserving unitary scattering operator to commute
with the translation along that axis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace Real
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace QM.WaveOperators

variable {n : ℕ}

/-- Symbol chosen so that the group at parameter one multiplies by the
Fourier character of the spatial translation by `a`. -/
def shiftSymbol (a ξ : Space n) : ℝ := 2 * π * ⟪a, ξ⟫_ℝ

theorem shiftSymbol_continuous (a : Space n) : Continuous (shiftSymbol a) := by
  unfold shiftSymbol
  fun_prop

def shiftGroup (a : Space n) : Dynamics (SpaceDHilbertSpace n) :=
  Dynamics.ofHamiltonian ⟨1, one_pos⟩ (multiplier (shiftSymbol a))
    (multiplier_selfAdjoint (shiftSymbol_continuous a).aestronglyMeasurable)

def shift (a : Space n) : SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  (fourierUnitary n).symm.toLinearIsometry.toContinuousLinearMap.comp
    (((shiftGroup a).U 1).comp (fourierUnitary n).toLinearIsometry.toContinuousLinearMap)

theorem fourier_shift (a : Space n) (x : SpaceDHilbertSpace n) :
    fourierUnitary n (shift a x) = (shiftGroup a).U 1 (fourierUnitary n x) :=
  (fourierUnitary n).apply_symm_apply _

theorem fourier_shift_ae (a : Space n) (x : SpaceDHilbertSpace n) :
    fourierUnitary n (shift a x) =ᵐ[volume]
      fun ξ => Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * fourierUnitary n x ξ := by
  rw [fourier_shift]
  refine (multiplier_evolve ⟨1, one_pos⟩ (shiftSymbol_continuous a).aestronglyMeasurable
    1 (fourierUnitary n x)).trans (Filter.Eventually.of_forall fun ξ => ?_)
  simp [phase, shiftSymbol]

theorem shift_inner (a : Space n) (x y : SpaceDHilbertSpace n) :
    ⟪shift a x, shift a y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← (fourierUnitary n).inner_map_map, fourier_shift, fourier_shift, Dynamics.inner,
    LinearIsometryEquiv.inner_map_map]

theorem shift_probe (a p : Space n) :
    shift a (Gaussian.probe p) = Gaussian.probe (a + p) := by
  apply (fourierUnitary n).injective
  apply Lp.ext
  unfold Gaussian.probe
  have he := fourier_shift_ae a (Gaussian.packet (half_pos pi_pos) p)
  rw [Gaussian.packet_frequency] at he
  rw [Gaussian.packet_frequency]
  filter_upwards [he, Gaussian.frequency_ae (half_pos pi_pos) (a + p),
    Gaussian.frequency_ae (half_pos pi_pos) p] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, Gaussian.profile, Gaussian.profile, ← Complex.exp_add]
  congr 1
  rw [inner_neg_left, inner_neg_left, inner_add_left]
  push_cast
  ring

namespace Particle

variable (P : Particle) (a : Space n)

/-- Translation character in the coordinates (energy, direction cosine). -/
def jointCharacter (z : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * π * (‖a‖ * Real.sqrt (z.1 / P.scale) * z.2) : ℝ) : ℂ) * Complex.I)

theorem jointCharacter_continuous : Continuous (P.jointCharacter a) := by
  unfold jointCharacter
  fun_prop

theorem jointCharacter_apply (ξ : Space n) :
    P.jointCharacter a (P.energy ξ, directionCos a (P.velocity ξ)) =
      Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  unfold jointCharacter
  simp only [energy, velocity, directionCos_scale _ _ P.velocityScale_pos,
    mul_div_cancel_left₀ _ P.scale_pos.ne', Real.sqrt_sq (norm_nonneg _), directionCos_reconstruct]

theorem shift_expectation (x : SpaceDHilbertSpace n) :
    ⟪x, shift a x⟫_ℂ = ∫ z, P.jointCharacter a z ∂P.jointLaw a x := by
  let g := fun ξ => (P.energy ξ, directionCos a (P.velocity ξ))
  have hg : Measurable g :=
    (P.energy_continuous n).measurable.prodMk
      ((directionCos_measurable a).comp (P.velocity_measurable n))
  have hμ : P.jointLaw a x = (density (fourierUnitary n x)).map g := by
    rw [jointLaw, velocityLaw, Measure.map_map
      ((P.kinetic_measurable n).prodMk (directionCos_measurable a)) (P.velocity_measurable n)]
    congr 1
    funext ξ
    simp only [Function.comp_apply, g, kinetic_velocity]
  rw [hμ, integral_map hg.aemeasurable (P.jointCharacter_continuous a).aestronglyMeasurable,
    ← (fourierUnitary n).inner_map_map, L2.inner_def]
  let v := fourierUnitary n x
  have hm : AEMeasurable (fun ξ => ENNReal.ofReal (‖v ξ‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [density, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [fourier_shift_ae a x] with ξ hξ
  unfold g
  rw [P.jointCharacter_apply, hξ, RCLike.inner_apply, ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.real_smul, mul_assoc, Complex.mul_conj', Complex.ofReal_pow, mul_comm]

variable (V : Potential)

local notation "H" => SpaceDHilbertSpace 3

/-- Conserving one angular law on every state forces the corresponding
translation symmetry of a unitary scattering operator. -/
theorem commutes_shift_of_angularLaw (u : Space 3)
    (hs : P.S V ∈ unitary (H →L[ℂ] H))
    (h : ∀ x, P.angularLaw u (P.S V x) = P.angularLaw u x) :
    shift u * P.S V = P.S V * shift u := by
  let S := P.S V
  let T := shift u
  have he (x : H) : ⟪S x, T (S x)⟫_ℂ = ⟪x, T x⟫_ℂ := by
    unfold S T
    rw [P.shift_expectation, P.shift_expectation, P.jointLaw_of_angularLaw V u h]
  have ha : star S * (T * S) = T := by
    have hi : (star S * (T * S)).toLinearMap = T.toLinearMap := by
      refine (ext_inner_map _ _).mp fun x => ?_
      change ⟪star S (T (S x)), x⟫_ℂ = ⟪T x, x⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (he x)
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hi x
  have hu : S * star S = 1 := (Unitary.mem_iff.mp hs).2
  have hb := congrArg (fun A => S * A) ha
  change S * (star S * (T * S)) = S * T at hb
  rw [← mul_assoc, hu, one_mul] at hb
  exact hb

/-- If two translated packets have different diagonal amplitudes, at
least one angular threshold changes probability for some input. -/
theorem exists_angular_change (hs : P.S V ∈ unitary (H →L[ℂ] H))
    (p y : Space 3)
    (hne : ⟪Gaussian.probe p, P.S V (Gaussian.probe p)⟫_ℂ ≠
      ⟪Gaussian.probe y, P.S V (Gaussian.probe y)⟫_ℂ) :
    ∃ (x : H) (t : ℝ),
      P.angularLaw (y - p) (P.S V x) (Iic t) ≠ P.angularLaw (y - p) x (Iic t) := by
  by_contra! h
  have hμ (x : H) : P.angularLaw (y - p) (P.S V x) = P.angularLaw (y - p) x :=
    Measure.ext_of_Iic _ _ (h x)
  have hc := P.commutes_shift_of_angularLaw V (y - p) hs hμ
  have ht := DFunLike.congr_fun hc (Gaussian.probe p)
  change shift (y - p) (P.S V (Gaussian.probe p)) =
    P.S V (shift (y - p) (Gaussian.probe p)) at ht
  apply hne
  rw [← shift_inner (y - p), ht, shift_probe, sub_add_cancel]

end Particle
end QM.WaveOperators
