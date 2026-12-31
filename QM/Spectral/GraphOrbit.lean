module

public import QM.Spectral.GraphDecay

/-!
# Total boundedness after a graph-compact measurement
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set

/-- Total boundedness is equivalent to subsequential Cauchy convergence.
Here only the reverse implication is needed, and the limit need not lie
in the original set. -/
theorem totallyBounded_of_cauchy_subsequence {X : Type*} [UniformSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) : TotallyBounded s := by
  intro V hV
  by_contra hn
  obtain ⟨u,hu,hsep⟩ :
      ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ ∀ n m, m < n → u n ∉ SetRel.ball V (u m) := by
    push Not at hn
    simp only [not_subset,mem_iUnion₂,not_exists,exists_prop] at hn
    simpa only [forall_and,forall_mem_image,not_and] using! seq_of_forall_finite_exists hn
  obtain ⟨φ,hφ,hc⟩ := h u hu
  obtain ⟨N,hN⟩ := hc.mem_entourage hV
  exact hsep (φ (N+1)) (φ N) (hφ (Nat.lt_add_one N))
    (hN (N+1) N N.le_succ le_rfl)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem measured_orbit_domain {K : H →L[ℂ] H} (hk : GraphCompact T K) (x : T.domain) :
    TotallyBounded (range fun t => K (evolve T sa h t x.val)) := by
  apply totallyBounded_of_cauchy_subsequence
  intro w hw
  choose t ht using hw
  let u := fun n => (⟨_,preserves_domain T sa h x (t n)⟩ : T.domain)
  have ha (n) : ‖(u n : H)‖ ≤ ‖x.val‖ := (norm_evolve T sa h _ _).le
  have hb (n) : ‖T (u n)‖ ≤ ‖T x‖ := by
    dsimp [u]
    rw [intertwines,norm_evolve]
  obtain ⟨φ,hφ,hc⟩ := hk u ha hb
  refine ⟨φ,hφ,?_⟩
  rw [← funext ht]
  exact hc

/-- A domain approximation is uniform over the entire time axis. -/
theorem measured_orbit {K : H →L[ℂ] H} (hk : GraphCompact T K) (x : H) :
    TotallyBounded (range fun t => K (evolve T sa h t x)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hc : Continuous (fun y => ‖K‖ * ‖x-y‖) :=
    continuous_const.mul (continuous_const.sub continuous_id).norm
  have hl : ‖K‖ * ‖x-x‖ < ε/2 := by
    rw [sub_self,norm_zero,mul_zero]
    exact half_pos hε
  obtain ⟨y,hy,he⟩ := mem_closure_iff_nhds.mp (sa.dense_domain x)
    _ ((hc.continuousAt (x := x)).preimage_mem_nhds (gt_mem_nhds hl))
  obtain ⟨s,hs,hc⟩ := Metric.totallyBounded_iff.mp
    (measured_orbit_domain T sa h hk ⟨y,he⟩) _ (half_pos hε)
  refine ⟨s,hs,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hc (mem_range_self t))
  refine Set.mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball.mpr ?_⟩
  have hdist : dist (K (evolve T sa h t x)) (K (evolve T sa h t y)) < ε/2 := by
    rw [dist_eq_norm_sub,← map_sub,← map_sub]
    refine (K.le_opNorm _).trans_lt ?_
    rw [norm_evolve]
    exact hy
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdist
    (Metric.mem_ball.mp hz')).trans_eq (add_halves ε))

end QM.Spectral
