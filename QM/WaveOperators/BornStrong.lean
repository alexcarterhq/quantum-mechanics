module

public import QM.WaveOperators.Optical
import Mathlib.Tactic.Linarith

/-!
# Strong coupling derivative under the square-integrable hypothesis

No factorization through two `L²` multipliers is required here. The
fixed-time Duhamel bound and dominated convergence give the wave-operator
derivative. A separate density argument gives strong continuity of the
adjoint at zero on the whole Hilbert space.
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

/-- A uniform fixed-time bound for the first iterate. -/
theorem iterate_one_bound (D : Dynamics H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖L.iterate P d D 1 t x‖ ≤
      1 / P.h.val * ∫ s in Ioc (0 : ℝ) t, ‖L.backward P d s x‖ := by
  rw [iterate, norm_smul, coefficient_norm, intervalIntegral.integral_of_le ht]
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr P.h.2).le
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [iterate, Dynamics.norm]

theorem backward_limit (x : H) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun z => (P.interacting (L.couple z)).U (-(d.time t)) x)
      (𝓝 0) (𝓝 ((U₀).U (-(d.time t)) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := (show Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0) from tendsto_id).abs.mul_const
    (1 / P.h.val * ∫ s in Ioc (0 : ℝ) t, ‖L.backward P d s x‖)
  rw [abs_zero, zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) (fun z => ?_)
  rw [L.duhamel_all, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (L.iterate_one_bound P d _ x ht) (abs_nonneg _)

/-- Exact correction per coupling, with a definition also at zero. -/
def waveResponse (x : H) : H := L.waveCoefficient P d U 0 x

theorem waveResponse_eq (hx : L.Probe P x) :
    (P.wave (L.couple c) d).W x - x = (c : ℂ) • L.waveResponse P d c x := by
  rw [L.wave_integral P d c hx]
  simp only [waveResponse, waveCoefficient, waveIntegrand, iterate, comparisonDerivative,
    integral_smul, mul_smul]

theorem waveResponse_limit (hx : L.Probe P x) :
    Tendsto (fun z => L.waveResponse P d z x) (𝓝 0) (𝓝 (L.bornVector P d x 1)) := by
  rw [bornVector_one, halfLine]
  unfold waveResponse waveCoefficient
  apply Tendsto.const_smul
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖L.contact P d x t‖)
    (Eventually.of_forall fun z => (L.waveIntegrand_continuous P d _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun t => ?_) (hx.finite d) ?_
  · rw [waveIntegrand, iterate, Dynamics.norm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact L.backward_limit P d (L.contact P d x t) (le_of_lt ht)

theorem wave_zero_probe (hx : L.Probe P x) : (P.wave (L.couple 0) d).W x = x := by
  apply sub_eq_zero.mp
  rw [L.waveResponse_eq P d 0 hx, Complex.ofReal_zero, zero_smul]

theorem wave_derivative (hx : L.Probe P x) :
    HasDerivAt (fun z => (P.wave (L.couple z) d).W x) (L.bornVector P d x 1) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((L.waveResponse_limit P d hx).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [zero_add, L.wave_zero_probe P d hx, L.waveResponse_eq P d z hx,
    Complex.coe_smul]
  exact (inv_smul_smul₀ (show z ≠ 0 from hz) (L.waveResponse P d z x)).symm

/-- Strong continuity at zero on the entire space, without the contact
condition on the individual state. -/
theorem wave_limit (x : H) :
    Tendsto (fun z => (P.wave (L.couple z) d).W x) (𝓝 0) (𝓝 x) := by
  let S := Set.range (Gaussian.packet (n := 3) (ρ := 1) zero_lt_one)
  have hS : x ∈ closure (Submodule.span ℂ S : Set H) := by
    change x ∈ (Submodule.span ℂ S).topologicalClosure
    rw [show (Submodule.span ℂ S).topologicalClosure = ⊤ from Gaussian.packet_span _ _]
    trivial
  have ht (y : H) (hy : y ∈ Submodule.span ℂ S) :
      Tendsto (fun z => (P.wave (L.couple z) d).W y) (𝓝 0) (𝓝 y) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      have hp := L.packet_probe P (ρ := 1) zero_lt_one p
      have hl := (L.wave_derivative P d hp).continuousAt.tendsto
      rwa [L.wave_zero_probe P d hp] at hl
    | zero => simp
    | add u v _ _ hu hv => simpa only [map_add] using hu.add hv
    | smul z y _ hy => simpa only [map_smul] using hy.const_smul z
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hS (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (ht y hy) (ε / 3) (by positivity)] with z hz
  refine lt_of_le_of_lt (dist_triangle _ ((P.wave (L.couple z) d).W y) _) ?_
  rw [LinearIsometry.dist_map]
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ y _)) ?_
  rw [dist_comm y x]
  linarith

/-- Transfer a moving state through the adjoint wave operator. -/
theorem back_limit {u : ℝ → H} (hu : Tendsto u (𝓝 0) (𝓝 x)) :
    Tendsto (fun z => (P.wave (L.couple z) d).back (u z)) (𝓝 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hu.sub (L.wave_limit P d x)).norm
  rw [sub_self, norm_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun z => ?_)
  have hb := (P.wave (L.couple z) d).back_norm_le (u z - (P.wave (L.couple z) d).W x)
  rwa [map_sub, WaveOperator.back_apply] at hb



theorem S_limit (x : H) : Tendsto (fun z => P.S (L.couple z) x) (𝓝 0) (𝓝 x) :=
  L.back_limit P .outgoing (L.wave_limit P .incoming x)

/-- The exact change per coupling, continuous at zero on probes. -/
def response (x : H) : H :=
  (P.wave (L.couple c) .outgoing).back
    (L.waveResponse P .incoming c x - L.waveResponse P .outgoing c x)

theorem response_limit (hx : L.Probe P x) :
    Tendsto (fun z => L.response P z x) (𝓝 0) (𝓝 (L.firstScattered P x)) :=
  L.back_limit P .outgoing ((L.waveResponse_limit P .incoming hx).sub
    (L.waveResponse_limit P .outgoing hx))

theorem response_eq (hx : L.Probe P x) :
    P.S (L.couple c) x - x = (c : ℂ) • L.response P c x := by
  rw [response, ← map_smul, smul_sub, ← L.waveResponse_eq P .incoming c hx,
    ← L.waveResponse_eq P .outgoing c hx, sub_sub_sub_cancel_right, map_sub,
    WaveOperator.back_apply]
  rfl

theorem S_zero (x : H) : P.S (L.couple 0) x = x :=
  tendsto_nhds_unique (tendsto_pure_nhds (fun z => P.S (L.couple z) x) 0)
    ((L.S_limit P x).mono_left (pure_le_nhds _))

/-- The strong derivative of the scattering operator, applied to a probe.
This requires only a bounded, square-integrable potential. -/
theorem S_derivative (hx : L.Probe P x) :
    HasDerivAt (fun z => P.S (L.couple z) x) (L.firstScattered P x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((L.response_limit P hx).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [zero_add, L.S_zero P, L.response_eq P z hx, Complex.coe_smul]
  exact (inv_smul_smul₀ (show z ≠ 0 from hz) (L.response P z x)).symm

end QM.WaveOperators.Localizer
