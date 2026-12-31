module

public import QM.Lindblad.Generator
import Mathlib.Tactic.Module

/-! # The short Kraus step, including its quadratic trace defect -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

def step (s : ℝ) : Super d := sandwich (1 + (s : ℂ) • M.drift) + s • M.gain

theorem step_cp {s : ℝ} (hs : 0 ≤ s) : CP (M.step s) :=
  cp_add (cp_sandwich _) (cp_scale M.gain_cp hs)

theorem step_apply (s : ℝ) (X : Mat d) :
    M.step s X =
      (1 + (s : ℂ) • M.drift) * X * (1 + (s : ℂ) • M.drift)ᴴ +
       (s : ℂ) • M.gain X := by
  rw [step, add_apply, sandwich_apply, smul_apply, Complex.coe_smul s (M.gain X)]

theorem step_expansion (s : ℝ) :
    M.step s = 1 + s • M.generator + s ^ 2 • sandwich M.drift := by
  apply ContinuousLinearMap.ext
  intro X
  rw [step_apply, add_apply, add_apply, one_apply_eq_self, smul_apply, smul_apply,
    ← Complex.coe_smul, ← Complex.coe_smul (s^2), Complex.ofReal_pow,
    generator_apply, sandwich_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

theorem step_trace (s : ℝ) (X : Mat d) :
    (M.step s X).trace = X.trace + (s : ℂ)^2 * (M.drift * X * M.driftᴴ).trace := by
  rw [step_expansion, add_apply, add_apply, one_apply_eq_self, smul_apply, smul_apply,
    sandwich_apply, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    generator_trace, smul_zero, add_zero, ← Complex.coe_smul, Complex.ofReal_pow, smul_eq_mul]

omit [DecidableEq d] in
private theorem vanishes (A : Super d) : (0 : ℝ) • A = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  rw [smul_apply, zero_smul]
  rfl

theorem step_zero : M.step 0 = 1 := by
  rw [step_expansion, zero_pow two_ne_zero, vanishes, vanishes, add_zero, add_zero]

theorem scaled_step_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => M.step (t*s)) (t • M.generator) 0 := by
  have ht : HasDerivAt (fun s : ℝ => t*s) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul t
  have hs₂ : HasDerivAt (fun s : ℝ => (t*s)^2) 0 0 := by
    simpa only [Pi.pow_def, mul_zero, Nat.reduceSub, pow_one, zero_mul] using ht.pow 2
  have hd := ((hasDerivAt_const (0:ℝ) (1 : Super d)).add
    (ht.smul_const M.generator)).add (hs₂.smul_const (sandwich M.drift))
  simpa only [Pi.add_def, ← M.step_expansion, vanishes, zero_add, add_zero] using hd

theorem step_derivative : HasDerivAt M.step M.generator 0 := by
  simpa using M.scaled_step_derivative 1

end Model

end QM.Lindblad
end
