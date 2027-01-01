module

public import QM.Lindblad.Relaxation.Peripheral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The decreasing stationary quadratic form

The squared observable norm in a stationary state decreases by the
sum of the corresponding squared jump commutators. The derivative
vanishes precisely when each commutator vanishes for a faithful state.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

def quadratic (ρ : MState d) (B : Mat d) : ℝ := (ρ.m * (Bᴴ * B)).trace.re

theorem quadratic_continuous (ρ : MState d) : Continuous (quadratic ρ) := by
  unfold quadratic
  fun_prop

theorem quadratic_nonneg (ρ : MState d) (B : Mat d) : 0 ≤ quadratic ρ B :=
  (Complex.nonneg_iff.mp (ρ.psd.trace_mul_nonneg
    (Matrix.posSemidef_conjTranspose_mul_self B))).1

theorem quadratic_eq_zero {ρ : MState d} (hp : ρ.m.PosDef) (B : Mat d) :
    quadratic ρ B = 0 ↔ B = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp [quadratic]⟩
  exact faithful_square hp <| Complex.ext h
    (Complex.nonneg_iff.mp (ρ.psd.trace_mul_nonneg
      (Matrix.posSemidef_conjTranspose_mul_self B))).2.symm

theorem quadratic_pos {ρ : MState d} (hp : ρ.m.PosDef) {B : Mat d} (hb : B ≠ 0) :
    0 < quadratic ρ B :=
  lt_of_le_of_ne (quadratic_nonneg _ _) (Ne.symm (mt (quadratic_eq_zero hp _).mp hb))

theorem quadratic_scale (ρ : MState d) (B : Mat d) (c : ℝ) :
    quadratic ρ (c • B) = c^2 * quadratic ρ B := by
  rw [quadratic, Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, Matrix.trace_smul,
    ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, sq]
  rfl

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

def dissipationRate (ρ : MState d) (B : Mat d) : ℝ :=
  ∑ i, quadratic ρ (B * M.jump i - M.jump i * B)

theorem dissipationRate_nonneg (ρ : MState d) (B : Mat d) :
    0 ≤ M.dissipationRate ρ B := Finset.sum_nonneg fun _ _ => quadratic_nonneg _ _

theorem dissipationRate_zero {ρ : MState d} (hp : ρ.m.PosDef) (B : Mat d) :
    M.dissipationRate ρ B = 0 ↔ ∀ i, Commute B (M.jump i) := by
  rw [dissipationRate, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => quadratic_nonneg _ _)]
  simp only [Finset.mem_univ, forall_true_left, quadratic_eq_zero hp, sub_eq_zero]
  rfl

theorem stationary_dissipation {ρ : MState d} (h : M.Stationary ρ) (B : Mat d) :
    (ρ.m * ((M.heisenberg B)ᴴ * B + Bᴴ * M.heisenberg B)).trace.re =
      -M.dissipationRate ρ B := by
  have hd := M.dissipation B B
  rw [sub_sub] at hd
  have ht := congrArg (fun X : Mat d => (ρ.m * X).trace.re) hd
  rw [mul_sub, Matrix.trace_sub, M.stationary_trace h, zero_sub, Complex.neg_re,
    Finset.mul_sum, Matrix.trace_sum, Complex.re_sum] at ht
  exact neg_eq_iff_eq_neg.mp ht

theorem quadratic_derivative {ρ : MState d} (h : M.Stationary ρ) (B : Mat d) (t : ℝ) :
    HasDerivAt (fun s => quadratic ρ (M.observable s B))
      (-M.dissipationRate ρ (M.observable t B)) t := by
  have hd := M.observable_derivative B t
  let tr := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.comp (left ρ.m)
  let ev := Complex.reCLM.comp (tr.restrictScalars ℝ)
  rw [← M.stationary_dissipation h]
  exact ev.hasFDerivAt.comp_hasDerivAt t (hd.star.mul hd)

theorem quadratic_antitone {ρ : MState d} (h : M.Stationary ρ) (B : Mat d) :
    Antitone (fun t => quadratic ρ (M.observable t B)) := by
  apply antitone_of_deriv_nonpos (fun t => (M.quadratic_derivative h B t).differentiableAt)
  intro t
  rw [(M.quadratic_derivative h B t).deriv]
  exact neg_nonpos.mpr (M.dissipationRate_nonneg _ _)

end Model

end QM.Lindblad
end
