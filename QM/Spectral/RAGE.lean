module

public import QM.Spectral.CompactMean
public import QM.Spectral.GraphOrbit
public import QM.Spectral.TransitionMean

/-!
# Time-averaged escape for the continuous spectral subspace
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

/-- Membership of the continuous spectral subspace expressed through
sharp energy tests, without an assumed absolutely continuous density. -/
def ContinuousState (x : H) : Prop := ∀ E : ℝ, event T sa {E} x = 0

theorem continuousState_iff (x : H) :
    ContinuousState T sa x ↔ ∀ E : ℝ, (resolution T sa).diagonalMeasure x {E} = 0 :=
  forall_congr' fun E => (diagonal_zero_iff T sa (measurableSet_singleton E) x).symm

theorem mean_return_zero_iff (x : H) :
    Tendsto (timeMean (fun t => ‖⟪x,evolve T sa h t x⟫_ℂ‖ ^ 2))
      (cocompact ℝ) (𝓝 0) ↔ ContinuousState T sa x := by
  rw [continuousState_iff, ← collision_zero_iff]
  have ht := survival_mean h T sa x
  exact ⟨fun hz => tendsto_nhds_unique ht hz, fun he => he ▸ ht⟩

/-- Continuous spectral states escape in time mean from every probe
with precompact image of the orbit. -/
theorem mean_escape {x : H} (hx : ContinuousState T sa x) (K : H →L[ℂ] H)
    (hc : TotallyBounded (Set.range fun t => K (evolve T sa h t x))) :
    Tendsto (timeMean (fun t => ‖K (evolve T sa h t x)‖ ^ 2)) (cocompact ℝ) (𝓝 0) := by
  refine compact_mean_decay (K.continuous.comp (strong_continuity T sa h x)) hc ?_
  intro y
  simpa only [ContinuousLinearMap.adjoint_inner_left,Function.comp_apply] using
    transition_vanish T sa h x (K.adjoint y) hx

/-- Continuous-subspace implication of the Ruelle–Amrein–Georgescu–Enss
theorem. The probe may be compact only on graph-bounded sets. -/
theorem rage {x : H} (hx : ContinuousState T sa x) {K : H →L[ℂ] H} (hk : GraphCompact T K) :
    Tendsto (timeMean (fun t => ‖K (evolve T sa h t x)‖ ^ 2)) (cocompact ℝ) (𝓝 0) :=
  mean_escape T sa h hx K (measured_orbit T sa h hk x)

end QM.Spectral
