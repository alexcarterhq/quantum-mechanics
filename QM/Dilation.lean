module

public import QM.Dilation.Events
public import QM.Dilation.Instrument
public import QM.Dilation.Joint
public import QM.Dilation.Minimal

/-!
# Finite outcome measurements on a complex Hilbert space

Use the reduced Hilbert space for a minimal realization of the effects.
Use the full register and an extra ready slot for an explicit unitary
implementation of the square-root instrument.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation

open ContinuousLinearMap QuantumMechanics
open ProbabilisticTheory.Classical

variable {ι H : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A minimal projection measurement reproduces every event of the POVM. -/
theorem minimal_naimark [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (N : (ProbabilisticTheory.quantum H).POVM ι) :
    ∃ R : Realization (ofPOVM N) (ofPOVM N).naimark.carrier,
      R.Minimal ∧ (adjoint R.V).comp R.V = 1 ∧
      ∀ s : Event ι, (adjoint R.V).comp ((∑ i ∈ outcomes s, R.P.event i).comp R.V) =
        (N.effect s : H →L[ℂ] H) :=
  ⟨(ofPOVM N).naimark.reduced, (ofPOVM N).naimark.reduced_minimal,
    (ofPOVM N).naimark.reduced.adjoint_comp, event_compression N _⟩

/-- Unitary coupling with a ready pointer, a projective test, then reading
the selected coordinate. The equality holds for the whole output operator. -/
theorem physical_measurement (M : Observable ι H) :
    ∃ U ∈ unitary (Register (Option ι) H →L[ℂ] Register (Option ι) H),
      ∀ i : ι, ∀ T : TraceClass H,
        push (coord (some i)) (Instrument.branch (test (some i))
          (push U (push (Observable.ready ι) T))) = M.branch i T :=
  ⟨M.coupling, M.coupling_unitary, M.implemented⟩

end QM.Dilation
