module

public import QM.WaveOperators.AngularScattering
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Angular regularity, truncation and almost-everywhere scattering amplitudes

The degree weight is `(1+l)^(2s)` on squared norms. A single angular
Sobolev derivative suffices for absolute summability in Hilbert space
and for almost-everywhere summation after Fourier transformation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology ENNReal

namespace QM.WaveOperators.Dollard.Angular

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) {s : ℕ}

/-- Keep precisely degrees `l < N`. -/
def cutoff (N : ℕ) (x : H) : H :=
  ∑ l ∈ Finset.range N, component A l x

theorem cutoff_tendsto (x : H) : Tendsto (fun N => cutoff A N x) atTop (𝓝 x) :=
  (expansion A x).tendsto_sum_nat

theorem component_cutoff (N l : ℕ) (x : H) :
    component A l (cutoff A N x) = if l < N then component A l x else 0 := by
  rw [cutoff,map_sum]
  simp_rw [component_sector A (component_mem A _ _) l]
  simp only [Finset.sum_ite_eq,Finset.mem_range]

theorem cutoff_pythagoras (N : ℕ) (x : H) :
    ‖cutoff A N x‖ ^ 2 + ‖x - cutoff A N x‖ ^ 2 = ‖x‖ ^ 2 := by
  apply (((parseval A (cutoff A N x)).add (parseval A (x - cutoff A N x))).congr_fun
    (g := fun l => ‖component A l x‖ ^ 2) ?_).unique (parseval A x)
  intro l
  simp only [map_sub,component_cutoff]
  split <;> simp

theorem cutoff_le (N : ℕ) (x : H) : ‖cutoff A N x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← cutoff_pythagoras A N x]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem cutoff_commutes (N : ℕ) (x : H) :
    cutoff A N (stationaryS A x) = stationaryS A (cutoff A N x) := by
  simp only [cutoff,component_stationaryS,map_sum]

/-- Finiteness of the degree-weighted spectral norm. -/
def Sobolev (s : ℕ) (x : H) : Prop :=
  Summable (fun l : ℕ => ((l : ℝ)+1) ^ (2*s) * ‖component A l x‖ ^ 2)

/-- The squared angular Sobolev norm. Use with the `Sobolev` hypothesis. -/
def moment (s : ℕ) (x : H) : ℝ :=
  ∑' l : ℕ, ((l : ℝ)+1) ^ (2*s) * ‖component A l x‖ ^ 2

theorem sobolev_zero (x : H) : Sobolev A 0 x := by
  simpa only [Sobolev,mul_zero,pow_zero,one_mul] using (parseval A x).summable

theorem sobolev_stationaryS (s : ℕ) (x : H) :
    Sobolev A s (stationaryS A x) ↔ Sobolev A s x := by
  simp only [Sobolev,angular_probability]

theorem moment_stationaryS (s : ℕ) (x : H) :
    moment A s (stationaryS A x) = moment A s x := by
  simp only [moment,angular_probability]

theorem moment_nonneg (s : ℕ) (x : H) : 0 ≤ moment A s x :=
  tsum_nonneg (by intro l; positivity)

theorem cutoff_error_sq (N : ℕ) {x : H} (hx : Sobolev A s x) :
    ((N : ℝ)+1) ^ (2*s) * ‖x - cutoff A N x‖ ^ 2 ≤ moment A s x := by
  apply hasSum_le _ ((parseval A (x - cutoff A N x)).mul_left _) (Summable.hasSum hx)
  intro l
  rw [map_sub,component_cutoff]
  split_ifs with hl
  · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  · rw [sub_zero]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (le_of_not_gt hl)) 1) _

theorem cutoff_error (N : ℕ) {x : H} (hx : Sobolev A s x) :
    ‖x - cutoff A N x‖ ≤ Real.sqrt (moment A s x) / ((N : ℝ)+1) ^ s := by
  rw [le_div_iff₀' (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul,mul_comm s]
  exact cutoff_error_sq A N hx
theorem sobolev_mono {r : ℕ} (hr : r ≤ s) {x : H} (hx : Sobolev A s x) :
    Sobolev A r x := by
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) hx
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (Nat.mul_le_mul_left 2 hr)

theorem absolute {x : H} (hs : 1 ≤ s) (hx : Sobolev A s x) :
    Summable (fun l => ‖component A l x‖) := by
  have h₁ := sobolev_mono A hs hx
  have h₂ : Summable (fun l : ℕ => 1 / ((l : ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) (h₂.add h₁)
  simp only [mul_one]
  let a := (l : ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  let b := ‖component A l x‖
  change b ≤ 1 / a ^ 2 + a ^ 2 * b ^ 2
  field_simp
  nlinarith [sq_nonneg (a ^ 2 * b - 1),show 0 ≤ a ^ 2 * b from mul_nonneg (sq_nonneg _)
    (norm_nonneg _)]

theorem expansion_ae {x : H} (hs : 1 ≤ s) (hx : Sobolev A s x) :
    ∀ᵐ q ∂volume, HasSum (fun l => component A l x q) (x q) := by
  have h := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr (absolute A hs hx))
  rw [(expansion A x).tsum_eq] at h
  exact h

theorem sobolev_fourier (s : ℕ) (x : H) : Sobolev A s (F x) ↔ Sobolev A s x := by
  simp only [Sobolev,component_fourier,LinearIsometryEquiv.norm_map]

/-- The physically scattered amplitude is the sum of the stationary
partial amplitudes almost everywhere at positive angular regularity. -/
theorem scattered_ae {x : H} (hs : 1 ≤ s) (hx : Sobolev A s x) :
    ∀ᵐ ξ ∂volume, HasSum (fun l =>
      Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F (component A l x) ξ)
        (F (stationaryS A x) ξ) := by
  have h := expansion_ae A hs <|
    (sobolev_fourier A s _).mpr ((sobolev_stationaryS A s _).mpr hx)
  have he : ∀ᵐ ξ ∂volume, ∀ l, F (stationaryS A (component A l x)) ξ =
      Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F (component A l x) ξ :=
    ae_all_iff.mpr (fun l => stationaryS_fourier A (component_mem A l x))
  filter_upwards [h,he] with ξ hξ hξ'
  apply hξ.congr_fun
  intro l
  rw [component_fourier,component_stationaryS,hξ']

theorem scattered_absolute_ae {x : H} (hs : 1 ≤ s) (hx : Sobolev A s x) :
    ∀ᵐ ξ ∂volume, Summable (fun l =>
      ‖Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F (component A l x) ξ‖) := by
  filter_upwards [scattered_ae A hs hx] with _ h using summable_norm_iff.mpr h.summable

end QM.WaveOperators.Dollard.Angular
