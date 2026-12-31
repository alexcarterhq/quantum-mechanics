module

public import QM.Coherent.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uncertainty in position and momentum

Let q and p be the oscillator's zero-point position and momentum scales.
The physical units satisfy 2 q p = ħ. The argument uses first applications
of both operators, so it does not require products of unbounded operators.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open scoped lp ComplexConjugate InnerProductSpace
open Complex (I)

def position (q : ℝ) (v : domain) : Space := (q : ℂ) • (annihilation v + creation v)

def momentum (p : ℝ) (v : domain) : Space := (I * p) • (creation v - annihilation v)

private theorem inner_self (x : Space) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K x

theorem creation_mean (v : domain) :
    ⟪v.val, creation v⟫_ℂ = conj ⟪v.val, annihilation v⟫_ℂ := by
  rw [← adjoint_pairing, inner_conj_symm]

theorem position_mean (q : ℝ) (v : domain) :
    ⟪v.val, position q v⟫_ℂ = ((2 * q * (⟪v.val, annihilation v⟫_ℂ).re : ℝ) : ℂ) := by
  rw [position, inner_smul_right, inner_add_right, creation_mean]
  apply Complex.ext <;> simp [-inner_conj_symm]
  ring

theorem momentum_mean (p : ℝ) (v : domain) :
    ⟪v.val, momentum p v⟫_ℂ = ((2 * p * (⟪v.val, annihilation v⟫_ℂ).im : ℝ) : ℂ) := by
  rw [momentum, inner_smul_right, inner_sub_right, creation_mean]
  apply Complex.ext <;> simp [-inner_conj_symm]
  ring

/-- Weak commutator identity on the common domain. -/
theorem cross_im (q p : ℝ) (v : domain) :
    (⟪position q v, momentum p v⟫_ℂ).im = q * p * ‖v.val‖ ^ 2 := by
  rw [position, momentum, inner_smul_left, inner_smul_right, inner_add_left,
    inner_sub_right, inner_sub_right, inner_self, inner_self,
    ← inner_conj_symm (creation v) (annihilation v)]
  simp [sq, -inner_conj_symm]
  rw [← sq ‖creation v‖, creation_norm_sq]
  ring

theorem centered_cross_im (q p x y : ℝ) (v : domain) :
    (⟪position q v - (x : ℂ) • v.val, momentum p v - (y : ℂ) • v.val⟫_ℂ).im =
      q * p * ‖v.val‖ ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
    inner_smul_left, inner_smul_left, inner_smul_right,
    ← inner_conj_symm (position q v) v.val, position_mean, momentum_mean, inner_self]
  simp [cross_im, sq]

/-- The lower bound holds even for arbitrary real trial centers x and y.
Taking them equal to the respective expectations gives the usual deviations. -/
theorem uncertainty (q p hbar x y : ℝ) (h : 2 * q * p = hbar)
    (v : domain) (hv : ‖v.val‖ = 1) :
    hbar / 2 ≤ ‖position q v - (x : ℂ) • v.val‖ * ‖momentum p v - (y : ℂ) • v.val‖ := by
  refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) _ _)
  refine le_trans ?_ (Complex.im_le_norm _)
  rw [centered_cross_im, hv, one_pow, mul_one]
  linarith

theorem annihilation_mean (α : ℂ) : ⟪state α, annihilation (vector α)⟫_ℂ = α := by
  rw [annihilation_eigenstate, inner_smul_right, inner_self, norm_state]
  simp

theorem position_mean_state (q : ℝ) (α : ℂ) :
    ⟪state α, position q (vector α)⟫_ℂ = ((2 * q * α.re : ℝ) : ℂ) := by
  have h := position_mean q (vector α)
  change ⟪state α, _⟫_ℂ = ((2 * q * (⟪state α, annihilation (vector α)⟫_ℂ).re : ℝ) : ℂ) at h
  rwa [annihilation_mean] at h

theorem momentum_mean_state (p : ℝ) (α : ℂ) :
    ⟪state α, momentum p (vector α)⟫_ℂ = ((2 * p * α.im : ℝ) : ℂ) := by
  have h := momentum_mean p (vector α)
  change ⟪state α, _⟫_ℂ = ((2 * p * (⟪state α, annihilation (vector α)⟫_ℂ).im : ℝ) : ℂ) at h
  rwa [annihilation_mean] at h

/-- The fluctuation in the creation operator is a unit vector perpendicular to the state. -/
def fluctuation (α : ℂ) : Space := creation (vector α) - conj α • state α

private theorem creation_inner_state (α : ℂ) :
    ⟪creation (vector α), state α⟫_ℂ = α := by
  have h : ⟪state α, creation (vector α)⟫_ℂ = conj α :=
    (creation_mean (vector α)).trans (congrArg (conj : ℂ → ℂ) (annihilation_mean α))
  rw [← inner_conj_symm, h, starRingEnd_self_apply]

theorem orthogonal_fluctuation (α : ℂ) : ⟪state α, fluctuation α⟫_ℂ = 0 := by
  rw [fluctuation, inner_sub_right, ← inner_conj_symm (state α) (creation (vector α)),
    creation_inner_state, inner_smul_right, inner_self, norm_state]
  simp

@[simp] theorem norm_fluctuation (α : ℂ) : ‖fluctuation α‖ = 1 := by
  have h := creation_norm_sq (vector α)
  change _ = _ + ‖state α‖ ^ 2 at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [fluctuation, norm_sub_sq (𝕜 := ℂ), h, annihilation_eigenstate, norm_smul, norm_smul,
    norm_state, Complex.norm_conj, inner_smul_right, creation_inner_state]
  change _ - 2 * (conj α * α).re + _ = _
  rw [mul_comm (conj α), Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  ring

theorem centered_position (q : ℝ) (α : ℂ) :
    position q (vector α) - ((2 * q * α.re : ℝ) : ℂ) • state α =
      (q : ℂ) • fluctuation α := by
  rw [position, annihilation_eigenstate, fluctuation]
  apply lp.ext
  funext n
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

theorem centered_momentum (p : ℝ) (α : ℂ) :
    momentum p (vector α) - ((2 * p * α.im : ℝ) : ℂ) • state α =
      (I * p) • fluctuation α := by
  rw [momentum, annihilation_eigenstate, fluctuation]
  apply lp.ext
  funext n
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

theorem position_deviation (q : ℝ) (α : ℂ) :
    ‖position q (vector α) - ((2 * q * α.re : ℝ) : ℂ) • state α‖ = |q| := by
  rw [centered_position, norm_smul, norm_fluctuation, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem momentum_deviation (p : ℝ) (α : ℂ) :
    ‖momentum p (vector α) - ((2 * p * α.im : ℝ) : ℂ) • state α‖ = |p| := by
  rw [centered_momentum, norm_smul, norm_fluctuation, mul_one, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Every coherent state saturates the uncertainty bound in physical units. -/
theorem minimum_uncertainty (q p hbar : ℝ) (hh : 0 < hbar) (h : 2 * q * p = hbar) (α : ℂ) :
    ‖position q (vector α) - ((2 * q * α.re : ℝ) : ℂ) • state α‖ *
    ‖momentum p (vector α) - ((2 * p * α.im : ℝ) : ℂ) • state α‖ = hbar / 2 := by
  rw [position_deviation, momentum_deviation, ← abs_mul, abs_of_pos (by linarith : 0 < q * p)]
  linarith

end QM.Coherent
end
