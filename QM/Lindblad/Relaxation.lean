module

public import QM.Lindblad.Relaxation.Contraction
public import QM.Lindblad.Continuity.Pure
public import QM.Lindblad.Statistics

/-!
# Convergence of finite open dynamics with a unique faithful equilibrium

The maps converge in superoperator norm to the replacement map
X ↦ tr(X)ρ. In particular every density tends to ρ and every POVM
probability tends to its stationary value.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

def tracePairing : Mat d →ₗ[ℂ] (Mat d → ℂ) where
  toFun X B := (X * B).trace
  map_add' X Y := by
    funext B
    exact (congrArg Matrix.trace (add_mul X Y B)).trans (Matrix.trace_add _ _)
  map_smul' z X := by
    funext B
    exact (congrArg Matrix.trace (smul_mul_assoc z X B)).trans (Matrix.trace_smul _ _)

theorem tracePairing_embedding : Topology.IsEmbedding (tracePairing (d := d)) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply LinearMap.isClosedEmbedding_of_injective
  rw [LinearMap.ker_eq_bot]
  exact fun X Y h => Matrix.ext_iff_trace_mul_right.mpr (congrFun h)

def replaceBy (ρ : MState d) : Super d :=
  ((Matrix.traceLinearMap d ℂ ℂ).smulRight ρ.m).toContinuousLinearMap

theorem replaceBy_apply (ρ : MState d) (X : Mat d) : replaceBy ρ X = X.trace • ρ.m := rfl

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

theorem observable_limit {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) (B : Mat d) :
    Tendsto (fun t => M.observable t B) atTop (𝓝 ((ρ.m * B).trace • (1 : Mat d))) := by
  let c := (ρ.m * B).trace
  have hb : (ρ.m * (B - c • (1 : Mat d))).trace = 0 := by
    rw [mul_sub, Matrix.trace_sub, mul_smul_comm, mul_one, Matrix.trace_smul,
      ρ.tr', smul_eq_mul, mul_one]
    exact sub_self _
  have ht := (M.centered_limit h hp hc hb).add_const (c • (1 : Mat d))
  rw [zero_add] at ht
  refine ht.congr fun t => ?_
  rw [show c • (1 : Mat d) = M.observable t (c • (1 : Mat d)) by
    rw [M.observable_smul, M.observable_one]]
  rw [← M.observable_add_op, M.observable_smul, M.observable_one, sub_add_cancel]

theorem matrix_limit {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) (X : Mat d) :
    Tendsto (fun t => M.flow t X) atTop (𝓝 (X.trace • ρ.m)) := by
  rw [tracePairing_embedding.tendsto_nhds_iff, tendsto_pi_nhds]
  intro B
  let f := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.comp (left X)
  have ht := (f.continuous.tendsto _).comp (M.observable_limit h hp hc B)
  change Tendsto (fun t => (X * M.observable t B).trace) atTop
    (𝓝 (X * ((ρ.m * B).trace • (1 : Mat d))).trace) at ht
  change Tendsto (fun t => (M.flow t X * B).trace) atTop (𝓝 ((X.trace • ρ.m) * B).trace)
  simp_rw [M.flow_duality]
  rw [mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul] at ht
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_comm X.trace]
  exact ht

theorem superoperator_limit {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) : Tendsto M.flow atTop (𝓝 (replaceBy ρ)) :=
  Continuity.pure_limit_iff.mpr fun ψ => M.matrix_limit h hp hc (MState.pure ψ).m

theorem relaxes {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) (σ : MState d) :
    Tendsto (fun t => M.channel t σ) atTop (𝓝 ρ) := by
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := M.matrix_limit h hp hc σ.m
  rw [σ.tr', one_smul] at he
  exact state_limit_iff.mpr (he.comp ht)

theorem equilibrium_statistics {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) (σ : MState d) {K : Type*} [Fintype K] (E : POVM K d) (i : K) :
    Tendsto (fun t => (E.measure (M.channel t σ) i : ℝ)) atTop (𝓝 (E.measure ρ i : ℝ)) := by
  simp_rw [Composite.born]
  have ht := state_limit_iff.mp (M.relaxes h hp hc σ)
  have he : Continuous (fun X : Mat d => (X * (E.mats i).mat).trace.re) := by fun_prop
  exact (he.tendsto _).comp ht

theorem relaxation_iff_unique {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef) :
    (∀ σ : MState d, Tendsto (fun t => M.channel t σ) atTop (𝓝 ρ)) ↔
      ∀ σ : MState d, M.Stationary σ → σ = ρ :=
  ⟨fun ht _ hs => M.attracts_unique ht hs, fun hu => M.relaxes h hp (M.scalar_of_unique h hp hu)⟩

end Model

end QM.Lindblad
end
