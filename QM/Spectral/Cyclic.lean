module

public import QM.Spectral.CyclicResolvent
public import QM.Spectral.CyclicWindow

/-!
# Spectral multiplicity one on a cyclic subspace
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- Generating a new cyclic space inside a cyclic space cannot enlarge it. -/
theorem eventSpan_le {v w : H} (hw : w ∈ eventSpan T sa v) :
    eventSpan T sa w ≤ eventSpan T sa v := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (eventSpan_closed T sa v)
  rintro _ ⟨B,hB,rfl⟩
  exact eventSpan_stable T sa v hB hw

/-- In a cyclic subspace there is no second, orthogonal copy of a spectral
type. A vector is forced to vanish when it is orthogonal to the spectral
orbit of another vector whose scalar measure dominates its own. -/
theorem event_cyclic_zero (v w z : H)
    (hw : w ∈ eventSpan T sa v) (hz : z ∈ eventSpan T sa v)
    (hac : (resolution T sa).diagonalMeasure z ≪ (resolution T sa).diagonalMeasure w)
    (ho : z ∈ (eventSpan T sa w)ᗮ) : z = 0 := by
  have hv : z ∈ (eventSpan T sa v)ᗮ := by
    rw [eventSpan_orthogonal]
    intro B hb
    have hbz := event_orthogonal_stable T sa w hb ho
    have hac' : (resolution T sa).diagonalMeasure (event T sa B z) ≪
        (resolution T sa).diagonalMeasure w := by
      rw [diagonal_event T sa hb]
      exact (Measure.restrict_le_self).absolutelyContinuous.trans hac
    have hp := (event_projection T sa B).isSelfAdjoint.star_eq
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hp]
    exact eventSpan_inner_zero T sa v w _ hw hac' hbz
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hv _ hz)

/-- If both vectors belong to one spectral cyclic subspace, absolute
continuity of their energy laws forces inclusion of their cyclic spans. -/
theorem event_cyclic_mem (v w z : H)
    (hw : w ∈ eventSpan T sa v) (hz : z ∈ eventSpan T sa v)
    (hac : (resolution T sa).diagonalMeasure z ≪ (resolution T sa).diagonalMeasure w) :
    z ∈ eventSpan T sa w := by
  let S := eventSpan T sa w
  have hm := eventSpan_le T sa hw (S.starProjection_apply_mem z)
  have he := event_cyclic_zero T sa v w _ hw ((eventSpan T sa v).sub_mem hz hm)
    ((eventSpan_residual_ac T sa w z).trans hac) (Submodule.sub_starProjection_mem_orthogonal z)
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm

theorem resolvent_cyclic_zero {E : ℝ} (he : (E : ℂ) ∈ T.resolventSet) (v w z : H)
    (hw : w ∈ resolventSpan T E v) (hz : z ∈ resolventSpan T E v)
    (hac : (resolution T sa).diagonalMeasure z ≪ (resolution T sa).diagonalMeasure w)
    (ho : ∀ B : Set ℝ, MeasurableSet B → ⟪z,event T sa B w⟫_ℂ = 0) : z = 0 :=
  event_cyclic_zero T sa v w z (resolventSpan_le_eventSpan T sa he v hw)
    (resolventSpan_le_eventSpan T sa he v hz) hac ((eventSpan_orthogonal T sa w z).mpr ho)

/-- Multiplicity one from a single real resolvent. No global simple-spectrum
assumption, positivity or discreteness of the generator is required. -/
theorem resolvent_cyclic_mem {E : ℝ} (he : (E : ℂ) ∈ T.resolventSet) (v w z : H)
    (hw : w ∈ resolventSpan T E v) (hz : z ∈ resolventSpan T E v)
    (hac : (resolution T sa).diagonalMeasure z ≪ (resolution T sa).diagonalMeasure w) :
    z ∈ eventSpan T sa w :=
  event_cyclic_mem T sa v w z (resolventSpan_le_eventSpan T sa he v hw)
    (resolventSpan_le_eventSpan T sa he v hz) hac

end QM.Spectral
