module

public import QM.Wave.Gaussian
public import QM.Coherent.Ladder

/-!
# Position and momentum on the normalized Hermite modes

The three-term Hermite recurrence gives the neighboring position modes.
Differentiation gives the momentum modes with a relative minus sign.
Both actions are certified in the graphs of the maximal self-adjoint
observables on L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Polynomial
open scoped ComplexInnerProductSpace ComplexConjugate

namespace QM.Wave.Oscillator

open Coherent (step)

private def factor (n : ℕ) : ℂ :=
  ((1 / Real.sqrt (2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ)

private theorem factor_next (n : ℕ) :
    (Real.sqrt 2 : ℂ) * step n * factor (n + 1) = factor n := by
  rw [step, factor, factor, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [show (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) =
      (2 * ((n : ℝ) + 1)) * (2 ^ n * (n.factorial : ℝ)) by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have h₁ := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
  have h₂ := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
  field_simp

private theorem factor_prev (n : ℕ) :
    (Real.sqrt 2 : ℂ) * Real.sqrt n * factor (n - 1) = 2 * n * factor n := by
  cases n with
  | zero => simp
  | succ n =>
    have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    rw [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_succ]
    change (Real.sqrt 2 : ℂ) * step n * factor n = _
    rw [← factor_next n, ← mul_assoc, mul_mul_mul_comm, hs, Coherent.step_sq]

variable (Q : Oscillator)

private def H (n : ℕ) (x : ℝ) : ℂ := physHermite n (x / Q.reference.ξ)

private theorem H_succ (n : ℕ) (x : ℝ) :
    Q.H (n + 1) x = 2 * ((x : ℂ) / Q.reference.ξ) * Q.H n x -
      2 * n * Q.H (n - 1) x := by
  unfold H
  rw [physHermite_succ_apply']
  push_cast
  rfl

private theorem mode_factor (n : ℕ) (x : ℝ) :
    Q.mode n x = factor n * Q.H n x * Q.mode 0 x :=
  congrFun (Q.reference.eigenfunction_eq_mul_eigenfunction_zero n) x

/-- The normalized Hermite recurrence in physical position units. -/
theorem position_mode (n : ℕ) (x : ℝ) :
    (x : ℂ) * Q.mode n x =
      (Q.positionWidth : ℂ) * ((Real.sqrt n : ℂ) * Q.mode (n - 1) x +
        step n * Q.mode (n + 1) x) := by
  have hξ := Complex.ofReal_ne_zero.mpr Q.reference.ξ_ne_zero
  rw [Q.mode_factor n x, Q.mode_factor (n - 1) x, Q.mode_factor (n + 1) x]
  rw [positionWidth, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  symm
  calc
    _ = (Q.reference.ξ : ℂ) / 2 *
        (((Real.sqrt 2 : ℂ) * Real.sqrt n * factor (n - 1)) * Q.H (n - 1) x +
          ((Real.sqrt 2 : ℂ) * step n * factor (n + 1)) * Q.H (n + 1) x) *
        Q.mode 0 x := by ring
    _ = _ := by
      rw [factor_prev, factor_next, Q.H_succ]
      field_simp
      ring

private theorem derivative_lower (n : ℕ) (x : ℝ) :
    deriv (Q.mode n) x =
      ((Real.sqrt 2 : ℂ) / Q.reference.ξ) * Real.sqrt n * Q.mode (n - 1) x -
      (x : ℂ) / (Q.reference.ξ : ℂ) ^ 2 * Q.mode n x := by
  cases n with
  | zero =>
    rw [mode, Q.reference.deriv_eigenfunction_zero]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      zero_sub, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  | succ n =>
    have hξ := Complex.ofReal_ne_zero.mpr Q.reference.ξ_ne_zero
    rw [Q.mode_factor (n.succ - 1) x, Q.mode_factor n.succ x]
    calc
      _ = factor (n + 1) / (Q.reference.ξ : ℂ) *
          ((2 * (n.succ : ℂ) * Q.H (n.succ - 1) x -
            (x : ℂ) / Q.reference.ξ * Q.H n.succ x) * Q.mode 0 x) := by
        rw [mode, Q.reference.deriv_eigenfunction_succ]
        simp only [factor, H, mode, Nat.succ_sub_one, Nat.cast_succ, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_one, smul_eq_mul]
        ring
      _ = ((Real.sqrt 2 : ℂ) * Real.sqrt n.succ * factor (n.succ - 1)) /
          Q.reference.ξ * Q.H (n.succ - 1) x * Q.mode 0 x -
          (x : ℂ) / (Q.reference.ξ : ℂ) ^ 2 *
            (factor n.succ * Q.H n.succ x * Q.mode 0 x) := by
        rw [factor_prev]
        field_simp
      _ = _ := by ring

theorem derivative_mode (n : ℕ) (x : ℝ) :
    deriv (Q.mode n) x = (Real.sqrt 2 : ℂ) / (2 * Q.reference.ξ) *
      ((Real.sqrt n : ℂ) * Q.mode (n - 1) x - step n * Q.mode (n + 1) x) := by
  have hξ := Complex.ofReal_ne_zero.mpr Q.reference.ξ_ne_zero
  rw [Q.derivative_lower, div_mul_eq_mul_div (x : ℂ), Q.position_mode,
    positionWidth, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  ring

/-- The lowering and raising vectors, including the square-root weights. -/
def lowerMode (n : ℕ) : Hilbert := (Real.sqrt n : ℂ) • Q.system.modes (n - 1)
def upperMode (n : ℕ) : Hilbert := step n • Q.system.modes (n + 1)

theorem lowerMode_ae (n : ℕ) :
    ⇑(Q.lowerMode n) =ᵐ[volume] fun x => (Real.sqrt n : ℂ) * Q.mode (n - 1) x := by
  filter_upwards [Q.mode_ae (n - 1), Lp.coeFn_smul (Real.sqrt n : ℂ)
    (Q.system.modes (n - 1))] with x hx he
  rw [lowerMode, he, Pi.smul_apply, hx, smul_eq_mul]

theorem upperMode_ae (n : ℕ) :
    ⇑(Q.upperMode n) =ᵐ[volume] fun x => step n * Q.mode (n + 1) x := by
  filter_upwards [Q.mode_ae (n + 1), Lp.coeFn_smul (step n)
    (Q.system.modes (n + 1))] with x hx he
  rw [upperMode, he, Pi.smul_apply, hx, smul_eq_mul]

theorem position_mode_graph (n : ℕ) :
    (Q.system.modes n, (Q.positionWidth : ℂ) • (Q.lowerMode n + Q.upperMode n)) ∈
      position.graph := by
  have he : ⇑((Q.positionWidth : ℂ) • (Q.lowerMode n + Q.upperMode n)) =ᵐ[volume]
      fun x : ℝ => (id x : ℂ) * Q.system.modes n x := by
    filter_upwards [Q.mode_ae n, Q.lowerMode_ae n, Q.upperMode_ae n, Lp.coeFn_smul
      (Q.positionWidth : ℂ) (Q.lowerMode n + Q.upperMode n),
      Lp.coeFn_add (Q.lowerMode n) (Q.upperMode n)] with x h₀ h₁ h₂ h₃ h₄
    rw [h₃, Pi.smul_apply, h₄, Pi.add_apply, h₁, h₂, h₀, smul_eq_mul, id_eq, Q.position_mode]
  have hm : Q.system.modes n ∈ (diagonal id).domain :=
    mem_diagonal_iff.mpr ((Lp.memLp _).ae_eq he)
  exact (LinearPMap.image_iff hm).mp (Lp.ext (he.trans (diagonal_apply_ae _ hm).symm))

theorem momentum_mode_graph (n : ℕ) :
    (Q.system.modes n, (Complex.I * Q.momentumWidth) • (Q.upperMode n - Q.lowerMode n)) ∈
      Q.momentumOperator.graph := by
  let z := (Real.sqrt 2 : ℂ) / (2 * Q.reference.ξ)
  have hd : ⇑(z • (Q.lowerMode n - Q.upperMode n)) =ᵐ[volume] deriv (Q.mode n) := by
    filter_upwards [Q.lowerMode_ae n, Q.upperMode_ae n,
      Lp.coeFn_smul z (Q.lowerMode n - Q.upperMode n),
      Lp.coeFn_sub (Q.lowerMode n) (Q.upperMode n)] with x h₁ h₂ h₃ h₄
    rw [h₃, Pi.smul_apply, h₄, Pi.sub_apply, h₁, h₂, smul_eq_mul, Q.derivative_mode]
  have hi : Integrable (deriv (Q.mode n)) := by
    have h₁ := (Q.reference.eigenfunction_integrable (n - 1)).const_mul (Real.sqrt n : ℂ)
    have h₂ := (Q.reference.eigenfunction_integrable (n + 1)).const_mul (step n)
    exact ((h₁.sub h₂).const_mul z).congr
      (Filter.Eventually.of_forall fun x => (Q.derivative_mode n x).symm)
  have hg := Q.momentum_derivative_graph (Q.mode_ae n) hd
    (Q.reference.eigenfunction_integrable n) (Q.differentiable_mode n) hi
  have hz : (-Complex.I * Q.hbar) * z = -(Complex.I * Q.momentumWidth) := by
    simp only [z, momentumWidth, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [smul_smul, hz, neg_smul, ← smul_neg, neg_sub] at hg
  exact hg

end QM.Wave.Oscillator
