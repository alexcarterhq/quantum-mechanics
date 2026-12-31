module

public import QM.Spectral.AtomicSum

/-!
# Precompactness of the orbit of a pure point vector
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

omit [InnerProductSpace ℂ H] in
/-- Addition and subtraction preserve precompactness of two synchronized
families, without any assumption of independence. -/
theorem compact_combine {ι : Type*} {f g : ι → H} (hf : TotallyBounded (range f))
    (hg : TotallyBounded (range g)) {b : H × H → H} (hb : Continuous b) :
    TotallyBounded (range fun t => b (f t, g t)) := by
  have hc := (hf.closure.isCompact_of_isClosed isClosed_closure).prod
    (hg.closure.isCompact_of_isClosed isClosed_closure)
  refine (hc.image hb).totallyBounded.subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨(f t,g t),⟨subset_closure (mem_range_self _),subset_closure (mem_range_self _)⟩,rfl⟩

theorem sharp_orbit (E : ℝ) (x : H) :
    TotallyBounded (range fun t => evolve T sa h t (event T sa {E} x)) := by
  have hc : Continuous (fun c : ℂ => c • event T sa {E} x) := continuous_id.smul continuous_const
  refine ((isCompact_sphere (0 : ℂ) 1).image hc).totallyBounded.subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨phase h E t,by simp [phase_norm],(sharp_phase T sa h E t x).symm⟩

theorem finite_sharp_orbit (F : Finset ℝ) (x : H) :
    TotallyBounded (range fun t => evolve T sa h t (∑ E ∈ F, event T sa {E} x)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,map_zero,range_const] using
      (isCompact_singleton (x := (0 : H))).totallyBounded
  | @insert E F he ih =>
    simp only [Finset.sum_insert he,map_add]
    exact compact_combine (sharp_orbit T sa h E x) ih (b := fun p => p.1 + p.2)
      (continuous_fst.add continuous_snd)

/-- The same finite set of energy shells approximates the state at all
positive and negative times. -/
theorem point_orbit {x : H} (hx : x ∈ pointSpace T sa) :
    TotallyBounded (range fun t => evolve T sa h t x) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hs := sharp_sum T sa x
  rw [(pointPart_eq_self T sa).mpr hx] at hs
  obtain ⟨F,hF⟩ := (Metric.tendsto_nhds.mp hs (ε/2) (half_pos hε)).exists
  let y := ∑ E ∈ F, event T sa {E} x
  obtain ⟨s,hs,hh⟩ := Metric.totallyBounded_iff.mp (finite_sharp_orbit T sa h F x) _
    (half_pos hε)
  refine ⟨s,hs,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,hz,hzt⟩ := mem_iUnion₂.mp (hh (mem_range_self t))
  refine mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball.mpr ?_⟩
  have hd : dist (evolve T sa h t x) (evolve T sa h t y) < ε/2 := by
    rw [dist_comm,dist_eq_norm,← map_sub,norm_evolve,← dist_eq_norm]
    exact hF
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hd (Metric.mem_ball.mp hzt)).trans_eq (add_halves ε))

end QM.Spectral
