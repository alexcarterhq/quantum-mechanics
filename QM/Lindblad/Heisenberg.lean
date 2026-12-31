module

public import QM.Lindblad.Channel
public import QuantumInfo.Channels.Dual

/-!
# Dual Lindblad dynamics

The trace pairing with a matrix is complex bilinear. Its dual flow
agrees with the unital completely positive Heisenberg channel for
nonnegative times, and evolves observables by the dual master equation.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

def dualAt (B : Mat d) : Super d →ₗ[ℂ] Mat d where
  toFun T := MatrixMap.dual T.toLinearMap B
  map_add' T S := by
    refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
    rw [mul_add, Matrix.trace_add, ← MatrixMap.Dual.trace_eq, ← MatrixMap.Dual.trace_eq,
      ← MatrixMap.Dual.trace_eq]
    change ((T X + S X)*B).trace = (T X * B).trace + (S X * B).trace
    rw [add_mul, Matrix.trace_add]
  map_smul' z T := by
    refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
    rw [mul_smul_comm, Matrix.trace_smul, ← MatrixMap.Dual.trace_eq, ← MatrixMap.Dual.trace_eq]
    change ((z • T X) * B).trace = z • (T X * B).trace
    rw [smul_mul_assoc, Matrix.trace_smul]

theorem duality (T : Super d) (X B : Mat d) :
    (T X * B).trace = (X * dualAt B T).trace := MatrixMap.Dual.trace_eq T.toLinearMap X B

theorem dualAt_one (B : Mat d) : dualAt B 1 = B := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
  rw [← duality, one_apply_eq_self]

theorem dualAt_mul (T S : Super d) (B : Mat d) :
    dualAt B (T*S) = dualAt (dualAt B T) S := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
  rw [← duality, ← duality, ← duality, mul_apply_eq_comp]

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

def heisenberg (B : Mat d) : Mat d := dualAt B M.generator

def observable (t : ℝ) (B : Mat d) : Mat d := dualAt B (M.flow t)

theorem generator_duality (X B : Mat d) :
    (M.generator X * B).trace = (X * M.heisenberg B).trace := duality _ _ _

theorem heisenberg_eq (B : Mat d) :
    M.heisenberg B = M.driftᴴ * B + B * M.drift + ∑ i, (M.jump i)ᴴ * B * M.jump i := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
  rw [← generator_duality, generator_apply, gain_apply, add_mul, add_mul,
    mul_add, mul_add, Finset.sum_mul, Finset.mul_sum]
  simp only [Matrix.trace_add, Matrix.trace_sum]
  congr 1
  · rw [add_comm, mul_assoc X M.driftᴴ, mul_assoc M.drift, Matrix.trace_mul_comm M.drift,
      mul_assoc X B]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (M.jump i) X, mul_assoc (M.jump i), Matrix.trace_mul_comm (M.jump i)]
  simp only [mul_assoc]

theorem heisenberg_one : M.heisenberg 1 = 0 := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
  rw [← generator_duality, mul_one, generator_trace, mul_zero, Matrix.trace_zero]

theorem flow_duality (t : ℝ) (X B : Mat d) :
    (M.flow t X * B).trace = (X * M.observable t B).trace := duality _ _ _

theorem observable_zero (B : Mat d) : M.observable 0 B = B := by
  rw [observable, flow_zero, dualAt_one]

theorem observable_one (t : ℝ) : M.observable t 1 = 1 := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X => ?_
  rw [← flow_duality, mul_one, mul_one, flow_trace]

theorem observable_add (t s : ℝ) (B : Mat d) :
    M.observable (t+s) B = M.observable s (M.observable t B) := by
  rw [observable, flow_add, dualAt_mul]
  rfl

private theorem map_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {A : E} {t : ℝ} (hd : HasDerivAt f A t) :
    HasDerivAt (fun u => L (f u)) (L A) t :=
  L.hasFDerivAt.comp_hasDerivAt t hd

theorem observable_derivative (B : Mat d) (t : ℝ) :
    HasDerivAt (fun s => M.observable s B) (M.heisenberg (M.observable t B)) t := by
  have hd : HasDerivAt M.flow (M.flow t * M.generator) t :=
    hasDerivAt_exp_smul_const M.generator t
  let ev := (dualAt B).toContinuousLinearMap.restrictScalars ℝ
  have he := map_deriv (E := Super d) (F := Mat d) (f := M.flow) ev hd
  change HasDerivAt _ (dualAt B (M.flow t * M.generator)) t at he
  rw [dualAt_mul] at he
  exact he

theorem observable_derivative' (B : Mat d) (t : ℝ) :
    HasDerivAt (fun s => M.observable s B) (M.observable t (M.heisenberg B)) t := by
  let ev := (dualAt B).toContinuousLinearMap.restrictScalars ℝ
  have he := map_deriv (E := Super d) (F := Mat d) (f := M.flow) ev (M.flow_derivative t)
  change HasDerivAt _ (dualAt B (M.generator * M.flow t)) t at he
  rw [dualAt_mul] at he
  exact he

theorem conserved_iff (B : Mat d) :
    (∀ t : ℝ, M.observable t B = B) ↔ M.heisenberg B = 0 := by
  constructor
  · intro h
    have hd := M.observable_derivative B 0
    rw [M.observable_zero, show (fun s => M.observable s B) = fun _ : ℝ => B from funext h] at hd
    exact hd.unique (hasDerivAt_const _ _)
  intro hg t
  have h (s : ℝ) : HasDerivAt (fun u => M.observable u B) 0 s := by
    have he := M.observable_derivative' B s
    rw [hg, show M.observable s 0 = 0 from map_zero (MatrixMap.dual (M.flow s).toLinearMap)] at he
    exact he
  exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0).trans (M.observable_zero B)

end Model

end QM.Lindblad
end
