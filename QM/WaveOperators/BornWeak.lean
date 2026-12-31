module

public import QM.WaveOperators.BornResponse
import Mathlib.Tactic.Ring

/-!
# The weak second term for bounded square-integrable potentials

For each pair of probes the time triangle converges as a scalar
integral. No integrable spatial majorant for the potential is imposed.
The second-order response at nonzero coupling retains the interacting
propagator between two insertions, and tends to its free counterpart.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction) (c : ℝ)
variable {x y : H}
local notation "U" => P.interacting (L.couple c)
local notation "U₀" => P.reference 3

/-- Integrate the scalar response before taking the coupling limit. -/
def halfSecond (D : Dynamics H) (x y : H) : ℂ :=
  coefficient P d * ∫ t in Ioi (0 : ℝ), L.pairedResponse P d D x y t

theorem halfSecond_limit (hx : L.Probe P x) (hy : L.Probe P y) :
    Tendsto (fun z => L.halfSecond P d (P.interacting (L.couple z)) x y) (𝓝 0)
      (𝓝 (L.halfSecond P d U₀ x y)) := by
  unfold halfSecond
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => L.cost P d x * ‖L.contact P d y t‖)
    (Eventually.of_forall fun z => (L.pairedResponse_continuous P d _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_) ((hy.finite d).const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact L.pairedResponse_bound P d _ hx y (le_of_lt ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (L.orbitResponse_limit P d x (le_of_lt ht)).inner tendsto_const_nhds

theorem twoContact_integrable (x y : H) (t : ℝ) :
    IntegrableOn (L.twoContact P d x y t) (Ioc 0 t) :=
  ((L.interaction_continuous P d x).inner (𝕜 := ℂ)
    (continuous_const (y := L.interaction P (d.time t) y))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

theorem twoContact_outer_integrable (hx : L.Probe P x) (hy : L.Probe P y) :
    IntegrableOn (fun t => ∫ r in Ioc 0 t, L.twoContact P d x y t r) (Ioi (0 : ℝ)) := by
  have hc : coefficient P d ≠ 0 := norm_pos_iff.mp (by
    rw [coefficient_norm]
    exact one_div_pos.mpr P.h.2)
  refine ((L.pairedResponse_integrable P d U₀ hx hy).const_mul (coefficient P d)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [pairedResponse, L.orbitResponse_inner P d x y (le_of_lt ht), inv_mul_cancel_left₀ hc]

/-- The unperturbed second scalar coefficient on one ray. -/
theorem halfSecond_formula (x y : H) :
    L.halfSecond P d U₀ x y = (-1 / (P.h.val : ℂ) ^ 2) *
      ∫ t in Ioi (0 : ℝ), ∫ r in Ioc 0 t, L.twoContact P d x y t r := by
  rw [halfSecond, ← coefficient_sq P d, sq, mul_assoc, ← integral_const_mul (coefficient P d)
    (fun t => ∫ r in Ioc (0 : ℝ) t, L.twoContact P d x y t r)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact L.orbitResponse_inner P d x y (le_of_lt ht)

theorem waveIntegrand_zero_integrable (D : Dynamics H) (hx : L.Probe P x) :
    IntegrableOn (L.waveIntegrand P d D 0 x) (Ioi 0) := by
  refine (hx.finite d).mono' (L.waveIntegrand_continuous P d D 0 x).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [waveIntegrand, iterate, Dynamics.norm]

/-- The exact one-ray matrix element, through second order. -/
theorem waveResponse_inner (hx : L.Probe P x) (hy : L.Probe P y) :
    ⟪x, L.waveResponse P d c y⟫_ℂ =
      L.halfBorn P d x y + (c : ℂ) * L.halfSecond P d U x y := by
  rw [waveResponse, waveCoefficient, inner_smul_right,
    ← integral_inner (L.waveIntegrand_zero_integrable P d U hy),
    halfBorn, halfSecond, mul_left_comm (c : ℂ), ← mul_add, ← integral_const_mul (c : ℂ),
    ← integral_add (L.transition_integrable P d x hy)
      ((L.pairedResponse_integrable P d U hx hy).const_mul (c : ℂ))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [waveIntegrand, iterate, ← (U).inner (d.time t), Dynamics.cancel',
    L.orbitResponse_eq P d c x, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  rfl

/-- A scalar with two interacting half-line terms and one cross term. -/
def secondResponse (x y : H) : ℂ :=
  conj (L.halfSecond P .outgoing U y x) + L.halfSecond P .incoming U x y +
    ⟪L.waveResponse P .outgoing c x, L.waveResponse P .incoming c y⟫_ℂ

/-- Scalar wave-packet coefficient valid even when an individual
second-order vector integral has not been shown to converge. -/
def weakSecondBorn (x y : H) : ℂ :=
  conj (L.halfSecond P .outgoing U₀ y x) + L.halfSecond P .incoming U₀ x y +
    ⟪L.bornVector P .outgoing x 1, L.bornVector P .incoming y 1⟫_ℂ

theorem secondResponse_limit (hx : L.Probe P x) (hy : L.Probe P y) :
    Tendsto (fun z => L.secondResponse P z x y) (𝓝 0) (𝓝 (L.weakSecondBorn P x y)) :=
  (((L.halfSecond_limit P .outgoing hy hx).conj).add (L.halfSecond_limit P .incoming hx hy)).add
    ((L.waveResponse_limit P .outgoing hx).inner (L.waveResponse_limit P .incoming hy))

theorem wave_eq_add (hx : L.Probe P x) :
    (P.wave (L.couple c) d).W x = x + (c : ℂ) • L.waveResponse P d c x :=
  (sub_eq_iff_eq_add'.mp (L.waveResponse_eq P d c hx))

/-- Exact second-order decomposition at all real couplings. -/
theorem weak_expansion (hx : L.Probe P x) (hy : L.Probe P y) :
    L.matrixElement P c x y = ⟪x, y⟫_ℂ + (c : ℂ) * L.firstBorn P x y +
      (c : ℂ) ^ 2 * L.secondResponse P c x y := by
  rw [matrixElement, Particle.S, scattering_amplitude,
    L.wave_eq_add P .outgoing c hx, L.wave_eq_add P .incoming c hy]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  rw [← inner_conj_symm (L.waveResponse P .outgoing c x) y,
    L.waveResponse_inner P .outgoing c hy hx, L.waveResponse_inner P .incoming c hx hy,
    map_add, map_mul, Complex.conj_ofReal, firstBorn, secondResponse]
  ring

/-- The limit of the second difference quotient requires no smallness
or `L¹` assumption. -/
theorem weak_second_limit (hx : L.Probe P x) (hy : L.Probe P y) :
    Tendsto (fun z : ℝ => (L.matrixElement P z x y - ⟪x, y⟫_ℂ -
      (z : ℂ) * L.firstBorn P x y) / (z : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 (L.weakSecondBorn P x y)) := by
  refine ((L.secondResponse_limit P hx hy).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [L.weak_expansion P z hx hy, ← sub_add_eq_sub_sub, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show z ≠ 0 from hz)))]

end QM.WaveOperators.Localizer
