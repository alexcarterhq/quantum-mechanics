module

public import QM.Spectral.PointOrbit

/-!
# The pure point criterion of the RAGE theorem
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem continuous_precompact_zero {x : H} (hx : ContinuousState T sa x)
    (ht : TotallyBounded (range fun t => evolve T sa h t x)) : x = 0 := by
  have hm := mean_escape T sa h hx (1 : H →L[ℂ] H) ht
  have hz : Tendsto (fun _ => ‖x‖ ^ 2) (cocompact ℝ) (𝓝 0) := by
    change Tendsto (fun s => ∫ u, ‖evolve T sa h (s*u) x‖ ^ 2 ∂window)
      (cocompact ℝ) (𝓝 0) at hm
    simpa only [norm_evolve,integral_const,probReal_univ,one_smul] using hm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hz))

/-- The orbit is precompact if and only if the state belongs to the
pure point spectral subspace. Purely singular continuous mass is excluded. -/
theorem point_orbit_iff (x : H) :
    TotallyBounded (range fun t => evolve T sa h t x) ↔ x ∈ pointSpace T sa := by
  refine ⟨fun ht => ?_, point_orbit T sa h⟩
  have hp := point_orbit T sa h (pointPart_mem T sa x)
  have hs := compact_combine ht hp (b := fun p => p.1 - p.2) (continuous_fst.sub continuous_snd)
  have he : x - pointPart T sa x = 0 := by
    apply continuous_precompact_zero T sa h (continuous_residual T sa x)
    simpa only [map_sub] using hs
  exact (pointPart_eq_self T sa).mp (sub_eq_zero.mp he).symm

theorem compact_orbit_iff (x : H) :
    IsCompact (closure (range fun t => evolve T sa h t x)) ↔ x ∈ pointSpace T sa := by
  rw [← point_orbit_iff T sa h]
  exact ⟨fun hc => hc.totallyBounded.subset subset_closure,
    fun ht => ht.closure.isCompact_of_isClosed isClosed_closure⟩

end QM.Spectral
