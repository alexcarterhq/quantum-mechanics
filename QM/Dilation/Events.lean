module

public import QM.Dilation.Trace

/-!
# Measurable outcomes and all Born probabilities

For finite outcome spaces with measurable singletons the singleton effects
of a Physlib POVM determine every event. The dilation reproduces the full
probability law for a density operator, including sums of outcomes.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation

open ContinuousLinearMap QuantumMechanics MeasureTheory
open ProbabilisticTheory.Classical
open scoped ComplexOrder

variable {H K ι : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem Realization.compress_sum {M : Observable ι H} (R : Realization M K) (s : Finset ι) :
    (adjoint R.V).comp ((∑ i ∈ s, R.P.event i).comp R.V) = ∑ i ∈ s, M.op i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [comp_apply, comp_apply, _root_.sum_apply, map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => R.compress_apply i x

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

def event (s : Finset ι) : Event ι := ⟨s, s.measurableSet⟩

def atom (i : ι) : Event ι := ⟨{i}, measurableSet_singleton i⟩

variable (N : (ProbabilisticTheory.quantum H).POVM ι)

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem union_effect {s t : Event ι} (h : Disjoint (s : Set ι) t) :
    (N.effect (s ∪ t) : H →L[ℂ] H) = (N.effect s : H →L[ℂ] H) + (N.effect t : H →L[ℂ] H) :=
  congrArg (fun A : (ProbabilisticTheory.quantum H).Observables => (A : H →L[ℂ] H))
    (N.effect_union h)

omit [Fintype ι] in
theorem singleton_sum (s : Finset ι) :
    (N.effect (event s) : H →L[ℂ] H) = ∑ i ∈ s, (N.effect (atom i) : H →L[ℂ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hh : event (∅ : Finset ι) ∪ event ∅ = event ∅ := Subtype.ext (by simp [event])
    have h := union_effect N (s := event ∅) (t := event ∅) (by simp [event])
    rw [hh] at h
    rw [Finset.sum_empty]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | @insert i s hi ih =>
    have hd : Disjoint (atom i : Set ι) (event s : Set ι) := by simpa [atom, event] using hi
    have he : event (insert i s) = atom i ∪ event s := Subtype.ext (by simp [event, atom])
    rw [he, union_effect N hd, ih, Finset.sum_insert hi]

/-- Turn the singleton effects of a measurable POVM into the finite family. -/
def ofPOVM : Observable ι H where
  op i := N.effect (atom i)
  positive i := (N.effect (atom i)).property.1
  complete := by
    have h : event (Finset.univ : Finset ι) = ⊤ := Subtype.ext (by simp [event])
    rw [← singleton_sum N, h, N.effect_top]
    rfl

def outcomes (s : Event ι) : Finset ι := by
  classical
  exact (s : Set ι).toFinset

theorem event_outcomes (s : Event ι) : event (outcomes s) = s := by
  classical
  exact Subtype.ext (by simp [event, outcomes])

theorem event_compression (R : Realization (ofPOVM N) K) (s : Event ι) :
    (adjoint R.V).comp ((∑ i ∈ outcomes s, R.P.event i).comp R.V) = (N.effect s : H →L[ℂ] H) := by
  rw [R.compress_sum]
  change ∑ i ∈ outcomes s, (N.effect (atom i) : H →L[ℂ] H) = _
  rw [← singleton_sum, event_outcomes]

variable (M : (ProbabilisticTheory.quantum H).Measurement ι)

/-- Equality for every measurable set, with a trace-class state on the enlarged space. -/
theorem pointer_law (R : Realization (ofPOVM M.povm) K) (ρ : DensityOperator H) (s : Event ι) :
    (Measurement.law M ρ : Measure ι).real s = ∑ i ∈ outcomes s,
      Measurement.born (prepare R.V R.isometry ρ).toState
        (ProbabilisticTheory.Effect.ofProjection (R.P.projection i)) := by
  rw [Measurement.law_event]
  simp_rw [R.pointer_born ρ, Measurement.born_density, TraceClass.trace_mulRight]
  change ((M.povm.effect s : H →L[ℂ] H) • ρ.val).trace.re =
    ∑ i ∈ outcomes s, (((ofPOVM M.povm).op i • ρ.val).trace).re
  rw [← event_compression M.povm R, R.compress_sum, Finset.sum_smul, map_sum, Complex.re_sum]

theorem pointer_law_ket (R : Realization (ofPOVM M.povm) K) (x : H) (hx : ‖x‖ = 1) (s : Event ι) :
    (Measurement.law M (Measurement.ketDensity x hx) : Measure ι).real s =
      ∑ i ∈ outcomes s, ‖R.P.event i (R.V x)‖ ^ 2 := by
  rw [pointer_law M R]
  exact Finset.sum_congr rfl fun i _ => (R.pointer_born _ i).trans (R.born i x hx)

end QM.Dilation
