module

public import QM.Lindblad.Probes
public import QM.Lindblad.Statistics

/-!
# Channel and generator tomography with the same pure probes

Each preparation is tested against each of the pure projectors.
The d⁴ probabilities determine the whole channel. Their initial right
derivatives determine the generator, and hence the entire semigroup.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal RealInnerProductSpace

namespace Probes

variable {d : Type*} [Fintype d] [DecidableEq d] (P : Probes d)

abbrev Label (d : Type*) [Fintype d] := Fin (Fintype.card d ^ 2)

def input (i : Label d) : MState d := MState.pure (P.ket i)

def response (D : Super d) (i j : Label d) : ℂ :=
  (D (P.input i).m * (P.input j).m).trace

theorem response_injective : Function.Injective P.response := by
  intro D E he
  apply P.embedding.injective
  funext i
  apply Matrix.ext_iff_trace_mul_right.mpr
  let f := (Matrix.traceLinearMap d ℂ ℂ).comp (left (D (P.input i).m)).toLinearMap
  let g := (Matrix.traceLinearMap d ℂ ℂ).comp (left (E (P.input i).m)).toLinearMap
  have hx : f = g := by
    apply LinearMap.ext_on P.spans
    rintro _ ⟨j, rfl⟩
    exact congrFun (congrFun he i) j
  exact fun X => DFunLike.congr_fun hx X

def transition (T : CPTPMap d d) (i j : Label d) : ℝ :=
  ((returnTest (P.ket j)).measure (T (P.input i)) true : ℝ)

theorem transition_trace (T : CPTPMap d d) (i j : Label d) :
    (P.transition T i j : ℂ) = P.response T.map.toContinuousLinearMap i j := by
  rw [transition, return_probability]
  exact HermitianMat.inner_eq_trace_rc _ _

theorem transition_injective : Function.Injective P.transition := by
  intro T S he
  have hm : T.map.toContinuousLinearMap = S.map.toContinuousLinearMap := by
    apply P.response_injective
    funext i j
    rw [← P.transition_trace, ← P.transition_trace, he]
  exact CPTPMap.ext (congrArg ContinuousLinearMap.toLinearMap hm)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem initial_slope (M : Model d ι) (i j : Label d) :
    Tendsto (fun t : ℝ => (((P.transition (M.channel t.toNNReal) i j -
        P.transition CPTPMap.id i j) / t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (P.response M.generator i j)) := by
  let f := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.comp
    (right (P.input j).m)
  have ht := (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (M.master_equation (P.input i).m 0)
  change HasDerivAt (fun t => (M.flow t (P.input i).m * (P.input j).m).trace)
    (M.generator (M.flow 0 (P.input i).m) * (P.input j).m).trace (0:ℝ) at ht
  rw [M.flow_zero, one_apply_eq_self] at ht
  refine ht.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [zero_add, M.flow_zero, one_apply_eq_self, Complex.ofReal_div, Complex.ofReal_sub,
    P.transition_trace, P.transition_trace, CPTPMap.id_map, response, response,
    ← Complex.coe_smul, Complex.ofReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm _ (t:ℂ)⁻¹]
  change _ = (t:ℂ)⁻¹ * (((M.channel t.toNNReal).map (P.input i).m * (P.input j).m).trace -
    ((P.input i).m * (P.input j).m).trace)
  rw [Model.channel_apply, Real.coe_toNNReal _ ht'.le]

theorem initial_rate (M : Model d ι) (i j : Label d) :
    Tendsto (fun t : ℝ => (P.transition (M.channel t.toNNReal) i j -
        P.transition CPTPMap.id i j) / t) (𝓝[>] 0)
      (𝓝 (P.response M.generator i j).re) :=
  (P.initial_slope M i j).re

theorem initial_response_real (M : Model d ι) (i j : Label d) :
    ((P.response M.generator i j).re : ℂ) = P.response M.generator i j := by
  have ht := P.initial_slope M i j
  have he := ht.re.ofReal
  exact tendsto_nhds_unique he ht

theorem determines_generator {M : Model d ι} {N : Model d κ}
    (h : ∀ i j, (P.response M.generator i j).re = (P.response N.generator i j).re) :
    M.generator = N.generator := by
  apply P.response_injective
  funext i j
  rw [← P.initial_response_real M, h, P.initial_response_real N]

theorem determines_channel {M : Model d ι} {N : Model d κ}
    (h : ∀ i j, (P.response M.generator i j).re = (P.response N.generator i j).re) :
    M.channel = N.channel := by
  funext t
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  rw [Model.channel_apply, Model.channel_apply, Model.flow, Model.flow,
    P.determines_generator h]

theorem same_channels {M : Model d ι} {N : Model d κ} :
    M.channel = N.channel ↔ M.generator = N.generator := by
  constructor
  · intro h
    obtain ⟨Q⟩ := probes_exist d
    apply Q.determines_generator
    intro i j
    refine tendsto_nhds_unique_of_eventuallyEq (Q.initial_rate M i j)
      (Q.initial_rate N i j) ?_
    rw [h]
  intro h
  obtain ⟨Q⟩ := probes_exist d
  exact Q.determines_channel (by rw [h]; intros; rfl)

theorem determines_energy [Nonempty d] {M : Model d ι} {N : Model d κ}
    (h : ∀ i j, (P.response M.generator i j).re = (P.response N.generator i j).re)
    (hM : Structure.Traceless M) (hN : Structure.Traceless N) (hh : M.hbar = N.hbar) :
    M.H = N.H ∧ M.gain = N.gain :=
  ⟨Structure.energy_unique hM hN (P.determines_generator h) hh,
    Structure.gain_unique hM hN (P.determines_generator h)⟩

end Probes

end QM.Lindblad
end
