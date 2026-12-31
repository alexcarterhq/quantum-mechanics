module

public import QM.WaveOperators.BornBound
import Mathlib.Tactic.Ring

/-!
# A convergent Born expansion of both wave operators

We expand the final propagator in the half-line comparison formula.
The exact remainder at order `n` contains a single interacting propagator.
An integrable localized free kernel bounds every new time interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Localizer

/-- Iterating a one-step expansion gives an identity at every order. -/
theorem expansion_exact {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f r : ℕ → E} {z : ℂ} (step : ∀ n, r n = f n + z • r (n+1)) (n : ℕ) :
    r 0 - ∑ i ∈ Finset.range n, z ^ i • f i = z ^ n • r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, step n, smul_add, add_sub_cancel_left,
      smul_smul, pow_succ]

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction) (c : ℝ)
variable {M N : Localizer} {a : ℝ} {x : H}
local notation "U" => P.interacting (L.couple c)
local notation "U₀" => P.reference 3

theorem product_probe (h : L.Product M N) (hx : M.Probe P x) : L.Probe P x := by
  refine ⟨hx.domain, fun e => ((hx.finite e).const_mul N.bound).mono'
    (L.contact_continuous P e x).norm.aestronglyMeasurable ?_⟩
  filter_upwards with t
  rw [Real.norm_of_nonneg (norm_nonneg _), contact, h]
  exact N.action_le _

/-- Free coefficients of the two wave operators. -/
def bornVector (x : H) : ℕ → H
  | 0 => x
  | n + 1 => L.waveCoefficient P d U₀ n x

/-- The exact remainder divided formally by the corresponding coupling power.
The definition works also for `c = 0`. -/
def bornTail (x : H) : ℕ → H
  | 0 => (P.wave (L.couple c) d).W x
  | n + 1 => L.waveCoefficient P d U n x

theorem bornTail_step (h : L.Product M N) (hx : M.Probe P x) (n : ℕ) :
    L.bornTail P d c x n = L.bornVector P d x n + (c : ℂ) • L.bornTail P d c x (n+1) := by
  cases n with
  | zero =>
    rw [bornTail, bornVector, bornTail, ← sub_eq_iff_eq_add', L.wave_integral P d c
      (L.product_probe P h hx)]
    simp only [comparisonDerivative, waveCoefficient, waveIntegrand, iterate, integral_smul,
      mul_smul]
  | succ n =>
    have he : L.waveIntegrand P d U n x = fun t => L.waveIntegrand P d U₀ n x t +
        (c : ℂ) • L.waveIntegrand P d U (n+1) x t :=
      funext fun t => L.iterate_step P d c n t _
    have hi := integral_add (L.waveIntegrand_integrable P d U₀ M N h n hx)
      ((L.waveIntegrand_integrable P d U M N h (n+1) hx).smul (c : ℂ))
    simp only [Pi.smul_apply, integral_smul] at hi
    simp only [bornTail, bornVector, waveCoefficient, he, hi, smul_add]
    rw [smul_comm _ (c : ℂ)]

theorem bornVector_bound (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (n : ℕ) :
    ‖L.bornVector P d x (n+1)‖ ≤ ratio P M N a ^ n * (N.bound * M.cost P d x) :=
  L.waveCoefficient_bound P d U₀ M N h ha n hx

theorem bornTail_bound (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (n : ℕ) :
    ‖L.bornTail P d c x (n+1)‖ ≤ ratio P M N a ^ n * (N.bound * M.cost P d x) :=
  L.waveCoefficient_bound P d U M N h ha n hx

theorem wave_remainder (h : L.Product M N) (hx : M.Probe P x) (n : ℕ) :
    (P.wave (L.couple c) d).W x -
      ∑ i ∈ Finset.range n, (c : ℂ) ^ i • L.bornVector P d x i =
        (c : ℂ) ^ n • L.bornTail P d c x n :=
  expansion_exact (L.bornTail_step P d c h hx) n

private theorem scale_bound {r C : ℝ} {u : H} {n : ℕ} (hu : ‖u‖ ≤ r ^ n * C) :
    ‖(c : ℂ) ^ (n+1) • u‖ ≤ |c| * (|c| * r) ^ n * C := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [pow_succ, mul_pow]
  ring

/-- Valid at arbitrary real coupling, including outside the convergence disk. -/
theorem wave_remainder_bound (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (n : ℕ) :
    ‖(P.wave (L.couple c) d).W x -
      ∑ i ∈ Finset.range (n+1), (c : ℂ) ^ i • L.bornVector P d x i‖ ≤
        |c| * (|c| * ratio P M N a) ^ n * (N.bound * M.cost P d x) := by
  rw [L.wave_remainder P d c h hx]
  exact scale_bound c (L.bornTail_bound P d c h ha hx n)

theorem summable_norm_wave (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hc : |c| * ratio P M N a < 1) :
    Summable fun i => ‖(c : ℂ) ^ i • L.bornVector P d x i‖ := by
  rw [← summable_nat_add_iff 1]
  have hr := mul_nonneg (abs_nonneg c) (ratio_nonneg P M N ha)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => scale_bound c (L.bornVector_bound P d h ha hx n))
    (((summable_geometric_of_lt_one hr hc).mul_left |c|).mul_right _)

/-- Norm-convergent time-ordered expansion, with absolute summability of the
vector terms. -/
theorem wave_hasSum (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hc : |c| * ratio P M N a < 1) :
    HasSum (fun i => (c : ℂ) ^ i • L.bornVector P d x i) ((P.wave (L.couple c) d).W x) := by
  rw [(L.summable_norm_wave P d c h ha hx hc).of_norm.hasSum_iff_tendsto_nat,
    ← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
  have hr := mul_nonneg (abs_nonneg c) (ratio_nonneg P M N ha)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hc).const_mul |c|).mul_const
    (N.bound * M.cost P d x)
  rw [mul_zero, zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [dist_comm, dist_eq_norm]
  exact L.wave_remainder_bound P d c h ha hx n

end QM.WaveOperators.Localizer
