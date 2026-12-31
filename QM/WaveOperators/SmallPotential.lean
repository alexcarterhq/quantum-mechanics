module

public import QM.WaveOperators.Completeness
public import QM.WaveOperators.VelocityProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A quantitative completeness theorem for bounded integrable potentials

Factor the interaction as `V = sign(V) √|V| √|V|`. For any split time
`a > 0` a sufficient condition for full wave ranges is
`a C + 2 (m/(2πℏ))^(3/2) ‖V‖₁ / √a < ℏ`, where `|V| ≤ C` a.e.
There is no sign, support, symmetry or smoothness condition on `V`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace Real
open scoped Topology

namespace QM.WaveOperators

namespace Localizer

variable {V : Potential} {C : ℝ}

/-- Real square root with the original sign retained. -/
def signedRoot (y : ℝ) : ℝ := if y < 0 then -Real.sqrt |y| else Real.sqrt |y|

theorem signedRoot_abs (y : ℝ) : |signedRoot y| = Real.sqrt |y| := by
  unfold signedRoot
  split_ifs <;> simp [Real.sqrt_nonneg]

theorem signedRoot_measurable : Measurable signedRoot := by
  unfold signedRoot
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const)
  · fun_prop
  · fun_prop

theorem signedRoot_mul (y : ℝ) : signedRoot y * Real.sqrt |y| = y := by
  unfold signedRoot
  split_ifs with h
  · rw [neg_mul, ← sq, Real.sq_sqrt (abs_nonneg y), abs_of_neg h, neg_neg]
  · rw [← sq, Real.sq_sqrt (abs_nonneg y), abs_of_nonneg (le_of_not_gt h)]

/-- Both real square-root factors belong to `L∞ ∩ L²`. -/
def rootFactor (hV : Integrable V.val) (hC : ∀ᵐ q ∂volume, |V.val q| ≤ C)
    (f : ℝ → ℝ) (hf : Measurable f) (he : ∀ y, |f y| = Real.sqrt |y|) : Localizer where
  potential := ⟨fun q => f (V.val q), by
    have hm : AEStronglyMeasurable (fun q => f (V.val q)) volume :=
      (hf.comp_aemeasurable hV.aemeasurable).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine hV.abs.congr (Eventually.of_forall fun q => ?_)
    simp only [Real.norm_eq_abs, he, Real.sq_sqrt (abs_nonneg _)]⟩
  bound := Real.sqrt C
  nonneg := Real.sqrt_nonneg _
  bounded := by
    filter_upwards [hC] with q hq
    exact (he _).trans_le (Real.sqrt_le_sqrt hq)

theorem rootFactor_sq (hV : Integrable V.val) (hC : ∀ᵐ q ∂volume, |V.val q| ≤ C)
    (f : ℝ → ℝ) (hf : Measurable f) (he : ∀ y, |f y| = Real.sqrt |y|) :
    ‖(rootFactor hV hC f hf he).potential.profile‖ ^ 2 = ∫ q, |V.val q| := by
  rw [Coulomb.l2_norm]
  apply integral_congr_ae
  filter_upwards [(rootFactor hV hC f hf he).potential.profile_ae] with q hq
  rw [hq, Complex.norm_real, Real.norm_eq_abs]
  change |f (V.val q)| ^ 2 = _
  rw [he, Real.sq_sqrt (abs_nonneg _)]

end Localizer

namespace Particle

variable (P : Particle) (V : Potential)

theorem dispersionConst_eq (n : ℕ) :
    P.dispersionConst n = (P.mass / (2 * π * P.h.val)) ^ ((n : ℝ) / 2) := by
  rw [dispersionConst, ← inv_div, ← velocityScale, P.velocityScale_eq, inv_div]

/-- Explicit smallness condition. The upper bound `C` need not be optimal. -/
def Small : Prop :=
  Integrable V.val ∧ ∃ C a : ℝ, 0 ≤ C ∧ (∀ᵐ q ∂volume, |V.val q| ≤ C) ∧ 0 < a ∧
    a * C + 2 * (P.mass / (2 * π * P.h.val)) ^ (3 / 2 : ℝ) * (∫ q, |V.val q|) /
      Real.sqrt a < P.h.val

open Localizer in
/-- Existence of the reversed wave operator for every bounded integrable
potential satisfying the displayed threshold. -/
theorem small_reverse (h : P.Small V) (d : Direction) :
    Nonempty (WaveOperator (P.reference 3) (P.interacting V) d) := by
  obtain ⟨hV, C, a, h₀, hC, ha, hs⟩ := h
  let f := fun y : ℝ => Real.sqrt |y|
  have hf : Measurable f := by unfold f; fun_prop
  have he : ∀ y, |f y| = Real.sqrt |y| := fun y => abs_of_nonneg (Real.sqrt_nonneg _)
  let L := rootFactor hV hC f hf he
  let R := rootFactor hV hC signedRoot signedRoot_measurable signedRoot_abs
  have hL : ‖L.potential.profile‖ ^ 2 = ∫ q, |V.val q| := rootFactor_sq _ _ _ _ _
  have hR : ‖R.potential.profile‖ ^ 2 = ∫ q, |V.val q| := rootFactor_sq _ _ _ _ _
  have hLR : ‖R.potential.profile‖ = ‖L.potential.profile‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hR.trans hL.symm)
  have hmul : ∀ᵐ q ∂volume, V.val q = R.potential.val q * L.potential.val q :=
    Eventually.of_forall fun q => (signedRoot_mul (V.val q)).symm
  refine L.reverse_exists P R V d hmul ha ?_
  have hC' : L.bound * R.bound = C := (Real.mul_self_sqrt h₀)
  rw [hC', amplitude, hLR, mul_assoc (P.dispersionConst 3), ← sq, hL, P.dispersionConst_eq, Nat.cast_ofNat,
    Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
  exact lt_of_eq_of_lt (by ring) hs

theorem small_surjective (h : P.Small V) (d : Direction) :
    Function.Surjective (P.wave V d).W :=
  (P.wave V d).surjective_iff_reverse.mpr (P.small_reverse V h d)

theorem small_range (h : P.Small V) (d : Direction) :
    (P.wave V d).range = ⊤ :=
  LinearMap.range_eq_top.mpr (P.small_surjective V h d)

/-- Unitary identification of the full free and interacting spaces. -/
def smallUnitary (h : P.Small V) (d : Direction) :
    SpaceDHilbertSpace 3 ≃ₗᵢ[ℂ] SpaceDHilbertSpace 3 :=
  LinearIsometryEquiv.ofSurjective (P.wave V d).W (P.small_surjective V h d)

theorem smallUnitary_apply (h : P.Small V) (d : Direction) (x : SpaceDHilbertSpace 3) :
    P.smallUnitary V h d x = (P.wave V d).W x := rfl

theorem small_S_unitary (h : P.Small V) :
    P.S V ∈ unitary (SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3) :=
  (P.S_unitary_iff V).mpr (by rw [P.small_range V h, P.small_range V h])

theorem small_S_probability (h : P.Small V) {x : SpaceDHilbertSpace 3} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (P.velocityLaw (P.S V x)) :=
  (P.S_probability_iff V hx).mpr (by rw [P.small_range V h]; trivial)

/-- For every incoming free state the outgoing velocity law is the one
predicted by the unitary scattering operator. -/
theorem small_S_flight (h : P.Small V) (x : SpaceDHilbertSpace 3)
    {E : Set (Space 3)} (hE : MeasurableSet E) :
    Tendsto (fun t => (density ((P.interacting V).U t ((P.wave V .incoming).W x))).real
      (flightEvent t E)) atTop (𝓝 ((P.velocityLaw (P.S V x)).real E)) :=
  (P.S_flight_iff V x).mpr (by rw [P.small_range V h]; trivial) E hE

theorem small_S_flight_uniform (h : P.Small V) (x : SpaceDHilbertSpace 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ E : Set (Space 3), MeasurableSet E →
      |(density ((P.interacting V).U t ((P.wave V .incoming).W x))).real
        (flightEvent t E) - (P.velocityLaw (P.S V x)).real E| < ε :=
  P.flight_uniform .outgoing (P.S V x) ((scattering_asymptote_iff
    (P.wave V .outgoing) (P.wave V .incoming) x).mpr
      (by rw [P.small_range V h]; trivial)) hε

theorem small_absolutelyContinuous (h : P.Small V) (y : SpaceDHilbertSpace 3) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure y ≪ volume :=
  P.range_absolutelyContinuous V .outgoing (by rw [P.small_range V h]; trivial)

theorem small_energy_nonnegative (h : P.Small V) (y : SpaceDHilbertSpace 3) :
    (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure y (Iio 0) = 0 :=
  P.range_energy_nonnegative V .outgoing (by rw [P.small_range V h]; trivial)

end Particle
end QM.WaveOperators
