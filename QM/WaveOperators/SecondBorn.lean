module

public import QM.WaveOperators.BornOrder
import Mathlib.Tactic.Ring

/-!
# Second Born amplitude with a cubic error bound

The test vector is outgoing and the initial vector incoming. Each integral
pairs the interaction on the outgoing vector at the later time with the
interaction on the incoming vector at the earlier time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (c : ℝ)
variable {M N : Localizer} {a : ℝ} {x y : H}

/-- The two same-side time triangles and the opposite-side rectangle. -/
def secondBorn (x y : H) : ℂ :=
  (-1 / (P.h.val : ℂ) ^ 2) * (⟪L.triangle P .outgoing x, y⟫_ℂ +
    ⟪L.halfLine P .outgoing x, L.halfLine P .incoming y⟫_ℂ +
    ⟪x, L.triangle P .incoming y⟫_ℂ)

theorem matrixCoefficient_two (x y : H) :
    L.matrixCoefficient P x y 2 = L.secondBorn P x y := by
  rw [matrixCoefficient, pairTerms, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, show 2-1 = (1 : ℕ) by rfl,
    show L.bornVector P .incoming y 0 = y by rfl,
    show L.bornVector P .outgoing x 0 = x by rfl,
    bornVector_one, bornVector_one, bornVector_two, bornVector_two, secondBorn]
  simp only [inner_smul_left, inner_smul_right, coefficient, Direction.time, Complex.ofReal_one,
    Complex.ofReal_neg, one_mul, map_pow, map_div₀, map_neg, map_one, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, div_pow, neg_sq, Complex.I_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem halfLine_inner (hx : L.Probe P x) (hy : L.Probe P y) :
    ⟪L.halfLine P .outgoing x, L.halfLine P .incoming y⟫_ℂ =
      ∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        ⟪L.interaction P t x, L.interaction P (-r) y⟫_ℂ := by
  rw [halfLine, halfLine, ← inner_conj_symm,
    ← integral_inner (L.interaction_integrable P .outgoing hx), ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [inner_conj_symm, ← integral_inner (L.interaction_integrable P .incoming hy)]
  rfl

/-- Explicit chronological formula. The two time arguments from left to right
are `(t,r)`, `(t,−r)` and `(−r,−t)` respectively. -/
theorem secondBorn_formula (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    L.secondBorn P x y = (-1 / (P.h.val : ℂ) ^ 2) *
      ((∫ t in Ioi (0 : ℝ), ∫ r in Ioc 0 t,
        ⟪L.interaction P t x, L.interaction P r y⟫_ℂ) +
       (∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        ⟪L.interaction P t x, L.interaction P (-r) y⟫_ℂ) +
       (∫ t in Ioi (0 : ℝ), ∫ r in Ioc 0 t,
        ⟪L.interaction P (-r) x, L.interaction P (-t) y⟫_ℂ)) := by
  rw [secondBorn, L.halfLine_inner P (L.product_probe P h hx) (L.product_probe P h hy),
    L.triangle_inner P .incoming h x hy, ← inner_conj_symm,
    L.triangle_inner P .outgoing h y hx, ← integral_conj]
  simp only [← integral_conj, inner_conj_symm, Direction.time]

/-- Uniform cubic error at arbitrary coupling. No interacting trajectory
enters the constant. -/
theorem secondBorn_error (h : L.Product M N) (ha : 0 < a)
    (hx : M.Probe P x) (hy : M.Probe P y) :
    ‖L.matrixElement P c x y - ⟪x, y⟫_ℂ - (c : ℂ) * L.firstBorn P x y -
      (c : ℂ) ^ 2 * L.secondBorn P x y‖ ≤ |c| ^ 3 *
      (ratio P M N a ^ 2 *
        ((N.bound * M.cost P .outgoing x) * ‖y‖ + ‖x‖ * (N.bound * M.cost P .incoming y)) +
       2 * ratio P M N a * (N.bound * M.cost P .outgoing x) * (N.bound * M.cost P .incoming y)) := by
  have he := L.matrix_remainder_bound P c h ha hx hy 1
  rw [show 1 + 2 = (2 : ℕ) + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, matrixCoefficient_zero, L.matrixCoefficient_one P
      (L.product_probe P h hx) (L.product_probe P h hy), matrixCoefficient_two,
    pow_zero, one_mul, pow_one, ← sub_sub, ← sub_sub, pairBound, pow_one,
    Nat.cast_one, show (1 : ℝ)+1 = 2 by ring] at he
  exact he

end QM.WaveOperators.Localizer
