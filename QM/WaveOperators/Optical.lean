module

public import QM.WaveOperators.BornIsometry
import Mathlib.Tactic.LinearCombination

/-!
# The packet optical identity at second order

Here amplitudes use `S = I + c A + c² B + …`. Accordingly `A` is skew
and `B+B* = −A*A` as forms on probes. The diagonal identity relates
the real part of the forward coefficient to the integrated strength
of the first-order outgoing vector.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle)
variable {M N : Localizer} {x y : H}

/-- The first scattering coefficient, as a vector in the outgoing free space. -/
def firstScattered (x : H) : H :=
  L.bornVector P .incoming x 1 - L.bornVector P .outgoing x 1

theorem firstScattered_eq (x : H) :
    L.firstScattered P x = (-Complex.I / (P.h.val : ℂ)) •
      (L.halfLine P .outgoing x + L.halfLine P .incoming x) := by
  rw [firstScattered, bornVector_one, bornVector_one, smul_add]
  simp only [coefficient, Direction.time, Complex.ofReal_neg, Complex.ofReal_one, neg_mul,
    one_mul, neg_div, neg_smul]
  abel

theorem firstBorn_inner (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    L.firstBorn P x y = ⟪x, L.firstScattered P y⟫_ℂ := by
  rw [← L.matrixCoefficient_one P (L.product_probe P h hx) (L.product_probe P h hy),
    matrixCoefficient, pairTerms, Finset.sum_range_one, Nat.sub_zero, firstScattered,
    inner_sub_right, show L.bornVector P .outgoing x 0 = x by rfl,
    show L.bornVector P .incoming y 0 = y by rfl]
  linear_combination L.wave_conservation_one P .outgoing h hx hy

theorem firstBorn_skew (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    L.firstBorn P x y + conj (L.firstBorn P y x) = 0 := by
  rw [L.firstBorn_inner P h hx hy, L.firstBorn_inner P h hy hx, inner_conj_symm,
    firstScattered, firstScattered, inner_sub_right, inner_sub_left]
  linear_combination L.wave_conservation_one P .incoming h hx hy -
    L.wave_conservation_one P .outgoing h hx hy

theorem secondBorn_split (x y : H) :
    L.secondBorn P x y =
      ⟪L.bornVector P .outgoing x 2, y⟫_ℂ + (⟪x, L.bornVector P .incoming y 2⟫_ℂ +
       ⟪L.bornVector P .outgoing x 1, L.bornVector P .incoming y 1⟫_ℂ) := by
  rw [← L.matrixCoefficient_two, matrixCoefficient, pairTerms,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero]
  rfl

/-- Off-diagonal, polarized form of the second-order optical identity. -/
theorem optical_identity (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    L.secondBorn P x y + conj (L.secondBorn P y x) =
      -⟪L.firstScattered P x, L.firstScattered P y⟫_ℂ := by
  rw [L.secondBorn_split P x y, L.secondBorn_split P y x]
  simp only [map_add, inner_conj_symm, firstScattered, inner_sub_left, inner_sub_right]
  linear_combination L.wave_conservation_two P .incoming h hx hy +
    L.wave_conservation_two P .outgoing h hx hy

/-- With `S−I` as the transition convention the real part enters here. -/
theorem optical_forward (h : L.Product M N) (hx : M.Probe P x) :
    -2 * (L.secondBorn P x x).re = ‖L.firstScattered P x‖ ^ 2 := by
  have he := congrArg Complex.re (L.optical_identity P h hx hx)
  have hi : (⟪L.firstScattered P x, L.firstScattered P x⟫_ℂ).re = ‖L.firstScattered P x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Complex.add_re, Complex.conj_re, Complex.neg_re, hi] at he
  linear_combination -he

end QM.WaveOperators.Localizer
