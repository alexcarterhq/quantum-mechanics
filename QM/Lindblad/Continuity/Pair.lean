module

public import QM.Lindblad.Probes
public import QM.Lindblad.Emission
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! # Polarization using physical two-level superpositions -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Polarization

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev unit (i j : d) : Mat d := Matrix.single i j 1

def pairVec (i j : d) (z : ℂ) (k : d) : ℂ :=
  (if i = k then 1 else 0) + (if j = k then z else 0)

def pair {i j : d} (h : i ≠ j) (z : ℂ) : Ket d :=
  Ket.normalize (pairVec i j z) ⟨i, by simp [pairVec, h.symm]⟩

theorem pair_norm {i j : d} (h : i ≠ j) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ k, ‖pairVec i j z k‖ ^ 2 = 2 := by
  have he (k : d) : ‖pairVec i j z k‖ ^ 2 =
      (if i = k then (1:ℝ) else 0) + (if j = k then 1 else 0) := by
    by_cases hi : i = k
    · subst k
      simp [pairVec, h.symm]
    by_cases hj : j = k <;> simp [pairVec, hi, hj, hz]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  norm_num

theorem pair_apply {i j : d} (h : i ≠ j) {z : ℂ} (hz : ‖z‖ = 1) (k : d) :
    pair h z k = pairVec i j z k / (Real.sqrt 2 : ℂ) := by
  simp only [pair, Ket.apply, Ket.normalize, pair_norm h hz]

theorem pair_density {i j : d} (h : i ≠ j) {z : ℂ} (hz : ‖z‖ = 1) :
    (2:ℂ) • (MState.pure (pair h z)).m =
      unit i i + (star z) • unit i j + z • unit j i + unit j j := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, MState.pure_apply, pair_apply h hz, pair_apply h hz,
    map_div₀, Complex.conj_ofReal, div_mul_div_comm, hs, mul_div_cancel₀ _ two_ne_zero]
  simp only [pairVec, map_add, apply_ite (starRingEnd ℂ), map_zero, map_one,
    add_mul, mul_add, Matrix.add_apply, Matrix.smul_apply, unit, Matrix.single_apply,
    smul_eq_mul, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, ite_and,
    ← Complex.star_def, hzz]
  by_cases hi : i = b
  · subst b
    simp [h.symm]
  by_cases hj : j = b <;> simp [hi, hj]

theorem real_part {i j : d} (h : i ≠ j) :
    (2:ℂ) • (MState.pure (pair h 1)).m - unit i i - unit j j = unit i j + unit j i := by
  rw [pair_density h norm_one, star_one, one_smul, one_smul]
  abel

theorem imag_part {i j : d} (h : i ≠ j) :
    Complex.I • ((2:ℂ) • (MState.pure (pair h Complex.I)).m - unit i i - unit j j) =
      unit i j - unit j i := by
  rw [pair_density h Complex.norm_I, Complex.star_def, Complex.conj_I]
  simp only [smul_sub, smul_add, smul_smul, mul_neg, Complex.I_mul_I]
  module

end Polarization

end QM.Lindblad
end
