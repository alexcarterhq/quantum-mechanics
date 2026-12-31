module

public import QM.Lindblad.Heisenberg

/-!
# Statistics after open evolution

The trace-dual channel pulls back every finite POVM. This reproduces
the whole outcome distribution and hence the classical record of the
square-root instrument. No equality of conditional updates is asserted.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

open scoped NNReal

variable {K : Type*} [Fintype K]

def pullback (t : ℝ≥0) (E : POVM K d) : POVM K d where
  mats i := (M.channel t).dual (E.mats i)
  nonneg i := (M.channel t).dual_pos (E.nonneg i)
  normalized := by rw [← map_sum, E.normalized, map_one]

theorem pullback_mat (t : ℝ≥0) (E : POVM K d) (i : K) :
    ((M.pullback t E).mats i).mat = M.observable t (E.mats i).mat := rfl

theorem pullback_born (t : ℝ≥0) (E : POVM K d) (ρ : MState d) :
    E.measure (M.channel t ρ) = (M.pullback t E).measure ρ := by
  refine ProbDistribution.ext fun i => ?_
  apply Subtype.ext
  rw [Composite.born, Composite.born, M.channel_state, M.pullback_mat, M.flow_duality]

theorem pullback_record [DecidableEq K] (t : ℝ≥0) (E : POVM K d) (ρ : MState d) :
    (E.measurementMap (M.channel t ρ)).traceLeft =
      MState.ofClassical ((M.pullback t E).measure ρ) := by
  rw [Composite.instrument_record, M.pullback_born]

/-- A real-time extension of each Born weight for differentiation at zero. -/
def weight (E : POVM K d) (ρ : MState d) (i : K) (s : ℝ) : ℝ :=
  (M.flow s ρ.m * (E.mats i).mat).trace.re

theorem weight_eq (t : ℝ≥0) (E : POVM K d) (ρ : MState d) (i : K) :
    M.weight E ρ i t = (E.measure (M.channel t ρ) i : ℝ) := by
  rw [Composite.born, channel_state]
  rfl

theorem weight_derivative (E : POVM K d) (ρ : MState d) (i : K) (t : ℝ) :
    HasDerivAt (M.weight E ρ i)
      (M.flow t ρ.m * M.heisenberg (E.mats i).mat).trace.re t := by
  let tr := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ
  let f := Complex.reCLM.comp (tr.comp ((right (E.mats i).mat).restrictScalars ℝ))
  rw [← M.generator_duality]
  exact f.hasFDerivAt.comp_hasDerivAt t (M.master_equation ρ.m t)

theorem conserved_measure (E : POVM K d) (h : ∀ i, M.heisenberg (E.mats i).mat = 0)
    (t : ℝ≥0) (ρ : MState d) : E.measure (M.channel t ρ) = E.measure ρ := by
  refine ProbDistribution.ext fun i => ?_
  apply Subtype.ext
  rw [Composite.born, Composite.born, M.channel_state, M.flow_duality,
    (M.conserved_iff _).mpr (h i)]

end Model

end QM.Lindblad
end
