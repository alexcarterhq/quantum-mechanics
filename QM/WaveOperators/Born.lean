module

public import QM.WaveOperators.BornWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first Born term with a quadratic remainder

For a real bounded square-integrable potential `V`, the matrix elements
of `S(cV)` have derivative at zero coupling given by the time integral
of `−i⟨U₀(t)x,V U₀(t)y⟩/ℏ`. The proof controls the remainder at every
real coupling using only the two free contact integrals on each half-line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

variable (L : Localizer) (P : Particle) (d : Direction) (c : ℝ)

local notation "H" => SpaceDHilbertSpace 3
local notation "U" => P.interacting (L.couple c)
local notation "U₀" => P.reference 3

/-- Free transition amplitude density at directed time. -/
def transition (x y : H) (t : ℝ) : ℂ :=
  ⟪(U₀).U (d.time t) x, L.contact P d y t⟫_ℂ

theorem transition_continuous (x y : H) : Continuous (L.transition P d x y) :=
  (((U₀).group.continuous x).comp d.continuous).inner (L.contact_continuous P d y)

theorem transition_conj (x y : H) (t : ℝ) :
    conj (L.transition P d y x t) = L.transition P d x y t := by
  rw [transition, transition, inner_conj_symm]
  exact L.action_symmetric _ _

theorem transition_integrable (x : H) {y : H} (hy : L.Probe P y) :
    IntegrableOn (L.transition P d x y) (Ioi 0) := by
  refine ((hy.finite d).const_mul ‖x‖).mono'
    (L.transition_continuous P d x y).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  refine (norm_inner_le_norm (𝕜 := ℂ) ((U₀).U (d.time t) x) _).trans ?_
  rw [Dynamics.norm]

/-- First-order correction in one wave direction. -/
def halfBorn (x y : H) : ℂ :=
  coefficient P d * ∫ t in Ioi (0 : ℝ), L.transition P d x y t

theorem comparisonDerivative_inner (x y : H) (t : ℝ) :
    ⟪x, L.comparisonDerivative P d c y t⟫_ℂ =
      (c : ℂ) * coefficient P d * ⟪(U).U (d.time t) x, L.contact P d y t⟫_ℂ := by
  rw [comparisonDerivative, inner_smul_right, ← (U).inner (d.time t), Dynamics.cancel']

variable {x y : H}

theorem halfBorn_error (hx : L.Probe P x) (hy : L.Probe P y) :
    ‖⟪x, (P.wave (L.couple c) d).W y - y⟫_ℂ - (c : ℂ) * L.halfBorn P d x y‖ ≤
      c ^ 2 * (L.cost P d x * L.cost P d y) := by
  let A := (|c| * (1 / P.h.val)) * (|c| * L.cost P d x)
  have hi := L.comparisonDerivative_integrable P d c hy
  rw [L.wave_integral P d c hy, ← integral_inner hi, halfBorn, ← mul_assoc,
    ← integral_const_mul, ← integral_sub (hi.const_inner x)
      ((L.transition_integrable P d x hy).const_mul _)]
  refine (norm_integral_le_of_norm_le ((hy.finite d).const_mul A) ?_).trans_eq ?_
  swap
  · rw [integral_const_mul]
    unfold A cost
    rw [show c ^ 2 = |c| ^ 2 by rw [sq_abs]]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [L.comparisonDerivative_inner, transition, ← mul_sub, ← inner_sub_left,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, coefficient_norm]
    unfold A
    rw [mul_assoc (|c| * (1 / P.h.val))]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (L.orbit_difference P d c hx (le_of_lt ht)) (norm_nonneg _)))
        (mul_nonneg (abs_nonneg _) (one_div_pos.mpr P.h.2).le)

/-- The first Born coefficient for the scattering matrix element with
outgoing test vector `x` and incoming vector `y`. -/
def firstBorn (x y : H) : ℂ :=
  conj (L.halfBorn P .outgoing y x) + L.halfBorn P .incoming x y

theorem firstBorn_formula (x y : H) :
    L.firstBorn P x y = (-Complex.I / (P.h.val : ℂ)) *
      ((∫ t in Ioi (0 : ℝ), L.transition P .outgoing x y t) +
        ∫ t in Ioi (0 : ℝ), L.transition P .incoming x y t) := by
  rw [firstBorn, halfBorn, halfBorn, map_mul, ← integral_conj]
  simp only [transition_conj, coefficient, Direction.time, Complex.ofReal_one,
    Complex.ofReal_neg, one_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The error constant involves only the unperturbed trajectories. -/
def remainderBound (x y : H) : ℝ :=
  L.cost P .outgoing y * L.cost P .outgoing x +
    L.cost P .incoming x * L.cost P .incoming y +
    L.cost P .outgoing x * L.cost P .incoming y

theorem remainderBound_nonneg (x y : H) : 0 ≤ L.remainderBound P x y :=
  add_nonneg (add_nonneg (mul_nonneg (L.cost_nonneg _ _ _) (L.cost_nonneg _ _ _))
    (mul_nonneg (L.cost_nonneg _ _ _) (L.cost_nonneg _ _ _)))
    (mul_nonneg (L.cost_nonneg _ _ _) (L.cost_nonneg _ _ _))

/-- The exact scattering amplitude at real coupling `c`. -/
def matrixElement (x y : H) : ℂ := ⟪x, P.S (L.couple c) y⟫_ℂ

private theorem expand (x y : H) :
    let a := (P.wave (L.couple c) .outgoing).W x - x
    let b := (P.wave (L.couple c) .incoming).W y - y
    L.matrixElement P c x y - ⟪x, y⟫_ℂ - (c : ℂ) * L.firstBorn P x y =
      conj (⟪y, a⟫_ℂ - (c : ℂ) * L.halfBorn P .outgoing y x) +
      (⟪x, b⟫_ℂ - (c : ℂ) * L.halfBorn P .incoming x y) + ⟪a, b⟫_ℂ := by
  dsimp only
  rw [matrixElement, Particle.S, scattering_amplitude, firstBorn, map_sub, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- Uniformly valid quadratic remainder, without a coupling threshold. -/
theorem firstBorn_error (hx : L.Probe P x) (hy : L.Probe P y) :
    ‖L.matrixElement P c x y - ⟪x, y⟫_ℂ - (c : ℂ) * L.firstBorn P x y‖ ≤
      c ^ 2 * L.remainderBound P x y := by
  rw [L.expand, remainderBound, mul_add, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [Complex.norm_conj]
    exact L.halfBorn_error P .outgoing c hy hx
  · exact L.halfBorn_error P .incoming c hx hy
  · refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (L.wave_difference P .outgoing c hx) (L.wave_difference P .incoming c hy)
      (norm_nonneg _) (mul_nonneg (abs_nonneg _) (L.cost_nonneg _ _ _))).trans_eq ?_
    rw [show c ^ 2 = |c| ^ 2 by rw [sq_abs]]
    ring

theorem matrixElement_zero (hx : L.Probe P x) (hy : L.Probe P y) :
    L.matrixElement P 0 x y = ⟪x, y⟫_ℂ := by
  have he := L.firstBorn_error P 0 hx hy
  simpa [sub_eq_zero] using he

/-- The scattering matrix element is differentiable at zero coupling,
and its derivative is the first Born term. -/
theorem firstBorn_derivative (hx : L.Probe P x) (hy : L.Probe P y) :
    HasDerivAt (fun r : ℝ => L.matrixElement P r x y) (L.firstBorn P x y) 0 := by
  refine HasDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  have ht : Tendsto (fun r : ℝ => |r| * L.remainderBound P x y) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => |r| * L.remainderBound P x y) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with r hr
  rw [L.matrixElement_zero P hx hy, sub_zero, Complex.real_smul, Real.norm_eq_abs]
  refine (L.firstBorn_error P r hx hy).trans ?_
  rw [show r ^ 2 = |r| ^ 2 by rw [sq_abs], sq, mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hr.le (abs_nonneg r)

/-- An explicit criterion certifying a nonidentity scattering operator. -/
theorem scattering_ne_one (hx : L.Probe P x) (hy : L.Probe P y)
    (hc : c ≠ 0) (hs : |c| * L.remainderBound P x y < ‖L.firstBorn P x y‖) :
    P.S (L.couple c) ≠ 1 := by
  intro he
  have hu := L.firstBorn_error P c hx hy
  rw [matrixElement, he, one_apply_eq_self, sub_self, zero_sub, norm_neg,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, show c ^ 2 = |c| ^ 2 by rw [sq_abs],
    sq, mul_assoc] at hu
  exact (not_lt.mpr hu) (mul_lt_mul_of_pos_left hs (abs_pos.mpr hc))

/-- Unequal diagonal Born coefficients separate the exact scattering
amplitudes below a quantitative coupling threshold. -/
theorem diagonal_distinct (hx : L.Probe P x) (hy : L.Probe P y)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hc : c ≠ 0)
    (hs : |c| * (L.remainderBound P x x + L.remainderBound P y y) <
      ‖L.firstBorn P x x - L.firstBorn P y y‖) :
    L.matrixElement P c x x ≠ L.matrixElement P c y y := by
  intro he
  let z := L.matrixElement P c y y
  have hu (v : H) (hv : L.Probe P v) (nv : ‖v‖ = 1) (hm : L.matrixElement P c v v = z) :
      ‖z - 1 - (c : ℂ) * L.firstBorn P v v‖ ≤ c ^ 2 * L.remainderBound P v v := by
    have ht := L.firstBorn_error P c hv hv
    rw [hm, inner_self_eq_norm_sq_to_K, nv] at ht
    simpa using ht
  have ha := (norm_sub_le _ _).trans (add_le_add (hu y hy ny rfl) (hu x hx nx he))
  rw [show z - 1 - (c : ℂ) * L.firstBorn P y y - (z - 1 - (c : ℂ) * L.firstBorn P x x) =
    (c : ℂ) * (L.firstBorn P x x - L.firstBorn P y y) by ring, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ← mul_add, show c ^ 2 = |c| ^ 2 by rw [sq_abs], sq, mul_assoc, add_comm
      (L.remainderBound P y y)] at ha
  exact (not_lt.mpr ha) (mul_lt_mul_of_pos_left hs (abs_pos.mpr hc))

/-- The same criterion rules out even a global phase. -/
theorem scattering_not_scalar (hx : L.Probe P x) (hy : L.Probe P y)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hc : c ≠ 0)
    (hs : |c| * (L.remainderBound P x x + L.remainderBound P y y) <
      ‖L.firstBorn P x x - L.firstBorn P y y‖) (z : ℂ) :
    P.S (L.couple c) ≠ z • 1 := by
  intro he
  apply L.diagonal_distinct P c hx hy nx ny hc hs
  simp only [matrixElement, he, _root_.smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, nx, ny]

end QM.WaveOperators.Localizer
