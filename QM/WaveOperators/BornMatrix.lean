module

public import QM.WaveOperators.BornConvolution
public import QM.WaveOperators.Born
import Mathlib.Tactic.Ring

/-!
# Born expansion of scattering matrix elements

The coefficient at order `n` sums over all ways of splitting the `n`
interactions between the outgoing and incoming half-lines. There are
exactly `n+1` contributions. We obtain absolute convergence in an
explicit interval, and an all-coupling error bound at every finite order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (c : ℝ)
variable {M N : Localizer} {a : ℝ} {x y : H}

/-- Order-`n` Born coefficient for the amplitude from `y` to `x`. -/
def matrixCoefficient (x y : H) : ℕ → ℂ :=
  pairTerms (L.bornVector P .outgoing x) (L.bornVector P .outgoing x)
    (L.bornVector P .incoming y)

theorem matrixCoefficient_eq (x y : H) (n : ℕ) :
    L.matrixCoefficient P x y n =
      ∑ i ∈ Finset.range (n+1), ⟪L.bornVector P .outgoing x i,
        L.bornVector P .incoming y (n-i)⟫_ℂ :=
  pairTerms_eq _ _ _

/-- Remainder with the coupling power removed. -/
def matrixTail (x y : H) : ℕ → ℂ :=
  pairTerms (L.bornVector P .outgoing x) (L.bornTail P .outgoing c x)
    (L.bornTail P .incoming c y)

theorem matrixTail_zero (x y : H) :
    L.matrixTail P c x y 0 = L.matrixElement P c x y := by
  simp only [matrixTail, pairTerms, bornTail, Finset.range_zero, Finset.sum_empty, add_zero,
    matrixElement, Particle.S, scattering_amplitude]

theorem matrixTail_step (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) (n : ℕ) :
    L.matrixTail P c x y n = L.matrixCoefficient P x y n +
      (c : ℂ) • L.matrixTail P c x y (n+1) :=
  pairTerms_step (L.bornTail_step P .outgoing c h hx)
    (L.bornTail_step P .incoming c h hy) n

/-- Exact finite-order formula, with no smallness assumption. -/
theorem matrix_remainder (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) (n : ℕ) :
    L.matrixElement P c x y -
      ∑ i ∈ Finset.range n, (c : ℂ) ^ i * L.matrixCoefficient P x y i =
        (c : ℂ) ^ n * L.matrixTail P c x y n := by
  rw [← L.matrixTail_zero]
  exact expansion_exact (L.matrixTail_step P c h hx hy) n

theorem matrixTail_bound (h : L.Product M N) (ha : 0 < a) (hx : M.Probe P x)
    (hy : M.Probe P y) (n : ℕ) :
    ‖L.matrixTail P c x y (n+2)‖ ≤ pairBound (ratio P M N a) ‖x‖ ‖y‖
      (N.bound * M.cost P .outgoing x) (N.bound * M.cost P .incoming y) n :=
  pairTerms_bound (by rw [bornVector]) (by rw [bornTail, LinearIsometry.norm_map])
    (L.bornVector_bound P .outgoing h ha hx) (L.bornTail_bound P .outgoing c h ha hx)
    (L.bornTail_bound P .incoming c h ha hy) n

/-- Explicit truncation error after retaining orders `0` to `n+1`. -/
theorem matrix_remainder_bound (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hy : M.Probe P y) (n : ℕ) :
    ‖L.matrixElement P c x y -
      ∑ i ∈ Finset.range (n+2), (c : ℂ) ^ i * L.matrixCoefficient P x y i‖ ≤
        |c| ^ (n+2) * pairBound (ratio P M N a) ‖x‖ ‖y‖
          (N.bound * M.cost P .outgoing x) (N.bound * M.cost P .incoming y) n := by
  rw [L.matrix_remainder P c h hx hy, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (L.matrixTail_bound P c h ha hx hy n) (by positivity)

theorem summable_norm_matrix (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hy : M.Probe P y) (hc : |c| * ratio P M N a < 1) :
    Summable fun i => ‖(c : ℂ) ^ i * L.matrixCoefficient P x y i‖ :=
  pairTerms_summable (X := ‖x‖) (Y := ‖y‖) (by rw [bornVector]) (by rw [bornVector])
    (L.bornVector_bound P .outgoing h ha hx) (L.bornVector_bound P .outgoing h ha hx)
    (L.bornVector_bound P .incoming h ha hy) (ratio_nonneg P M N ha) hc

/-- The entire packet Born series converges to the actual scattering
amplitude whenever the dimensionless kernel bound is below one. -/
theorem matrix_hasSum (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hy : M.Probe P y) (hc : |c| * ratio P M N a < 1) :
    HasSum (fun i => (c : ℂ) ^ i * L.matrixCoefficient P x y i) (L.matrixElement P c x y) := by
  rw [(L.summable_norm_matrix P c h ha hx hy hc).of_norm.hasSum_iff_tendsto_nat,
    tendsto_iff_dist_tendsto_zero]
  have ht := pairTerms_summable (X := ‖x‖) (Y := ‖y‖) (by rw [bornVector])
    (by rw [bornTail, LinearIsometry.norm_map])
    (L.bornVector_bound P .outgoing h ha hx) (L.bornTail_bound P .outgoing c h ha hx)
    (L.bornTail_bound P .incoming c h ha hy) (ratio_nonneg P M N ha) hc
  simp only [dist_comm _ (L.matrixElement P c x y), dist_eq_norm, L.matrix_remainder P c h hx hy]
  exact ht.tendsto_atTop_zero

end QM.WaveOperators.Localizer
