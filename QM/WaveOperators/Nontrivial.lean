module

public import QM.WaveOperators.BallProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nontrivial unitary scattering by a ball

At every sufficiently small nonzero signed coupling, scattering by a
ball is unitary and is not a scalar phase. At least one of two explicit
translated Gaussian inputs has strictly subunit survival probability.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric QuantumMechanics SpaceDHilbertSpace Real
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators

namespace Gaussian

/-- Normalized incident packet for the scattering experiment. -/
def probe {n : ℕ} (p : Space n) : SpaceDHilbertSpace n := packet (half_pos pi_pos) p

theorem probe_norm {n : ℕ} (p : Space n) : ‖probe p‖ = 1 := packet_unit p

theorem probe_overlap {n : ℕ} (p y : Space n) :
    ⟪probe p, probe y⟫_ℂ = Complex.exp (-(π : ℂ) * (‖p - y‖ : ℂ) ^ 2) := by
  unfold probe
  rw [← (fourierUnitary n).inner_map_map, packet_frequency, packet_frequency, L2.inner_def]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (π : ℂ).re from pi_pos) (2 * (π : ℂ) * Complex.I) (p - y)
  have hπ := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [div_self hπ, Complex.one_cpow, one_mul,
    show (2 * (π : ℂ) * Complex.I) ^ 2 * (‖p - y‖ : ℂ) ^ 2 / (4 * (π : ℂ)) =
      -(π : ℂ) * (‖p - y‖ : ℂ) ^ 2 by
        rw [mul_pow, Complex.I_sq]
        field_simp
        ring] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [frequency_ae (half_pos pi_pos) p, frequency_ae (half_pos pi_pos) y]
    with ξ hp hy
  rw [hp, hy, RCLike.inner_apply]
  simp only [profile, ← Complex.exp_conj, map_add, map_mul, map_neg, map_pow, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, inner_sub_left, inner_neg_left]
  congr 1
  push_cast
  ring

end Gaussian

private theorem unitary_ray {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : H →L[ℂ] H} (hS : S ∈ unitary (H →L[ℂ] H))
    {x : H} (nx : ‖x‖ = 1) (hx : ¬ ‖⟪x, S x⟫_ℂ‖ ^ 2 < 1) :
    S x = ⟪x, S x⟫_ℂ • x := by
  have ns := (ContinuousLinearMap.norm_map_of_mem_unitary hS x).trans nx
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [nx]; exact one_ne_zero)
  have hn' : S x ≠ 0 := norm_ne_zero_iff.mp (by rw [ns]; exact one_ne_zero)
  have he : ‖⟪x, S x⟫_ℂ‖ = ‖x‖ * ‖S x‖ := by
    apply le_antisymm (norm_inner_le_norm _ _)
    rw [nx, ns, mul_one]
    by_contra! hlt
    exact hx (by simpa using pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0))
  obtain ⟨r, _, hr⟩ := (norm_inner_eq_norm_iff hn hn').mp he
  rw [hr, inner_smul_right, inner_self_eq_norm_sq_to_K, nx]
  simp

/-- Two nonorthogonal unit inputs with distinct diagonal scattering
amplitudes cannot both return to their original quantum ray. -/
theorem survival_lt_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : H →L[ℂ] H} (hS : S ∈ unitary (H →L[ℂ] H))
    {x y : H} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ ≠ 0)
    (he : ⟪x, S x⟫_ℂ ≠ ⟪y, S y⟫_ℂ) :
    ‖⟪x, S x⟫_ℂ‖ ^ 2 < 1 ∨ ‖⟪y, S y⟫_ℂ‖ ^ 2 < 1 := by
  by_contra h
  obtain ⟨hx, hy⟩ := not_or.mp h
  have ex := unitary_ray hS nx hx
  have ey := unitary_ray hS ny hy
  have hpair (z : H) (hz : S z = ⟪z, S z⟫_ℂ • z) (hn : ⟪x, z⟫_ℂ ≠ 0) :
      conj (⟪x, S x⟫_ℂ) * ⟪z, S z⟫_ℂ = 1 := by
    have hi := ContinuousLinearMap.inner_map_map_of_mem_unitary hS x z
    rw [ex, hz, inner_smul_left, inner_smul_right, ← mul_assoc] at hi
    exact mul_right_cancel₀ hn (hi.trans (one_mul _).symm)
  have hxx := hpair x ex (by rw [inner_self_eq_norm_sq_to_K, nx]; simp)
  exact he (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hxx) (hxx.trans (hpair y ey hxy).symm))

namespace Particle

open Gaussian Localizer

variable (P : Particle) (p y : Space 3) (r a : ℝ)

/-- The piecewise constant potential of signed height `c` on the ball. -/
def ballStep (p : Space 3) (r c : ℝ) : Potential :=
  Potential.step (E := ball p r) measurableSet_ball measure_ball_lt_top.ne c

/-- Bound on the coupling guaranteeing both completeness and separation
of the exact diagonal matrix elements. All data use only free evolution. -/
def ballThreshold : ℝ :=
  let L := region (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
  let x := probe p
  let z := probe y
  min (P.depth a (ball p r))
    (‖L.firstBorn P x x - L.firstBorn P z z‖ /
      (1 + (L.remainderBound P x x + L.remainderBound P z z)))

variable {p y r a}

theorem ballThreshold_pos (hr : 0 < r) (ha : 0 < a) (hy : 2 * r ≤ dist y p) :
    0 < P.ballThreshold p y r a := by
  let L := region (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
  refine lt_min (P.depth_pos ha _) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_))
    (add_pos_of_pos_of_nonneg one_pos (add_nonneg (L.remainderBound_nonneg P _ _)
      (L.remainderBound_nonneg P _ _))))
  exact firstBorn_ball_ne P (half_pos pi_pos) hr hy

/-- A concrete scattering experiment. The two incident Gaussian packets
carry unit norm. At least one has return probability strictly below one.
Both signs of the potential are allowed. -/
theorem ball_scattering (ha : 0 < a)
    {c : ℝ} (hc : c ≠ 0) (hsmall : |c| < P.ballThreshold p y r a) :
    let V := ballStep p r c
    P.Small V ∧
    P.S V ∈ unitary (SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3) ∧
    (∀ z : ℂ, P.S V ≠ z • 1) ∧
    (‖⟪probe p, P.S V (probe p)⟫_ℂ‖ ^ 2 < 1 ∨ ‖⟪probe y, P.S V (probe y)⟫_ℂ‖ ^ 2 < 1) := by
  intro V
  let L := region (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
  have hv : L.couple c = V := region_couple _ _ _
  obtain ⟨hdepth, hB⟩ := lt_min_iff.mp hsmall
  have hs : P.Small V :=
    P.depth_small (E := ball p r) measurableSet_ball measure_ball_lt_top.ne ha hdepth.le
  have hu := P.small_S_unitary V hs
  refine ⟨hs, hu, ?_⟩
  let B := L.remainderBound P (probe p) (probe p) + L.remainderBound P (probe y) (probe y)
  have hB₀ : 0 ≤ B := add_nonneg (L.remainderBound_nonneg P _ _) (L.remainderBound_nonneg P _ _)
  have he : |c| * B < ‖L.firstBorn P (probe p) (probe p) - L.firstBorn P (probe y) (probe y)‖ := by
    have h₁ := (lt_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hB₀)).mp hB
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg c)) h₁
  have hp₀ : L.Probe P (probe p) := L.packet_probe P _ _
  have hy₀ : L.Probe P (probe y) := L.packet_probe P _ _
  have hn := L.scattering_not_scalar P c hp₀ hy₀ (probe_norm p) (probe_norm y) hc he
  have hne := L.diagonal_distinct P c hp₀ hy₀ (probe_norm p) (probe_norm y) hc he
  unfold Localizer.matrixElement at hne
  rw [hv] at hn hne
  exact ⟨hn, survival_lt_one hu (probe_norm p) (probe_norm y)
    (by rw [probe_overlap]; exact Complex.exp_ne_zero _) hne⟩

/-- Every positive-radius ball admits a nonempty open coupling interval
around zero with nontrivial unitary scattering away from zero. -/
theorem exists_nontrivial_interval (p : Space 3) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, c ≠ 0 → |c| < δ →
      P.Small (ballStep p r c) ∧
      P.S (ballStep p r c) ∈ unitary (SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3) ∧
      ∀ z : ℂ, P.S (ballStep p r c) ≠ z • 1 := by
  obtain ⟨v, hv⟩ := exists_norm_eq (Space 3) (by positivity : 0 ≤ 2 * r)
  have hy : 2 * r ≤ dist (v + p) p := by rw [dist_eq_norm, add_sub_cancel_right, hv]
  refine ⟨_, P.ballThreshold_pos hr zero_lt_one hy, fun c hc hs => ?_⟩
  obtain ⟨h₁, h₂, h₃, _⟩ := P.ball_scattering zero_lt_one hc hs
  exact ⟨h₁, h₂, h₃⟩

end Particle
end QM.WaveOperators
