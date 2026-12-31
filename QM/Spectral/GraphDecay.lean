module

public import QM.Spectral.WeakDecay

/-!
# Local decay for observables compact on the graph domain
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

/-- Compactness after restriction to bounded sets in the graph norm.
The bounded operator K itself need not be compact on the whole space. -/
def GraphCompact (K : H →L[ℂ] H) : Prop :=
  ∀ (u : ℕ → T.domain) {A B : ℝ},
    (∀ n, ‖(u n : H)‖ ≤ A) → (∀ n, ‖T (u n)‖ ≤ B) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => K (u (φ n)).val)

theorem event_domain (s : Set ℝ) (x : T.domain) :
    event T sa s x.val ∈ T.domain := by
  apply (domain_iff_differentiable T sa (⟨1,zero_lt_one⟩ : Hbar) _ 0).mpr
  let b : Hbar := ⟨1,zero_lt_one⟩
  have he : (fun t => evolve T sa b t (event T sa s x.val)) =
      (event T sa s) ∘ (fun t => evolve T sa b t x.val) :=
    funext fun t => DFunLike.congr_fun (commute_event T sa b t s).eq x.val
  rw [he]
  exact ((event T sa s).restrictScalars ℝ).differentiableAt.comp 0
    (derivative T sa b x 0).differentiableAt

/-- A graph-bounded orbit with vanishing weak limit becomes norm small
after applying a graph-compact operator. -/
theorem graph_decay_domain {K : H →L[ℂ] H} (hk : GraphCompact T K) (x : T.domain)
    (hw : ∀ y, Tendsto (fun t => ⟪y,evolve T sa h t x.val⟫_ℂ) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => K (evolve T sa h t x.val)) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]; infer_instance
  by_contra hbad
  obtain ⟨t,ht,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  let u := fun n => (⟨_, preserves_domain T sa h x (t n)⟩ : T.domain)
  have ha (n) : ‖(u n : H)‖ ≤ ‖x.val‖ := (norm_evolve T sa h _ _).le
  have hb (n) : ‖T (u n)‖ ≤ ‖T x‖ := by
    dsimp [u]
    rw [intertwines, norm_evolve]
  obtain ⟨φ,hφ,hc⟩ := hk u ha hb
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have hi := (hw (K.adjoint z)).comp (ht.comp hφ.tendsto_atTop)
  simp only [ContinuousLinearMap.adjoint_inner_left] at hi
  have hz0 : z = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) hz) hi)
  rw [hz0] at hz
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
  exact he (φ n) hn

/-- No regularity or finite energy moment is required of the input. -/
theorem event_graph_decay {K : H →L[ℂ] H} (hk : GraphCompact T K)
    (s : Set ℝ) (ha : ∀ u, (resolution T sa).diagonalMeasure (event T sa s u) ≪ volume)
    (x : H) :
    Tendsto (fun t => K (evolve T sa h t (event T sa s x))) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let P := event T sa s
  have hc : Continuous (fun y => ‖K‖ * ‖P (x-y)‖) :=
    continuous_const.mul (P.continuous.comp (continuous_const.sub continuous_id)).norm
  have hl : ‖K‖ * ‖P (x - x)‖ < ε / 2 := by
    rw [sub_self, map_zero, norm_zero, mul_zero]
    exact half_pos hε
  obtain ⟨y,hy,he⟩ := mem_closure_iff_nhds.mp (sa.dense_domain x)
    _ ((hc.continuousAt (x := x)).preimage_mem_nhds (gt_mem_nhds hl))
  have hd := graph_decay_domain T sa h hk ⟨_, event_domain T sa s ⟨y,he⟩⟩
    (event_weak_decay T sa h s ha y)
  filter_upwards [Metric.tendsto_nhds.mp hd (ε/2) (half_pos hε)] with t ht
  let U := evolve T sa h t
  have hdif : dist (K (U (P x))) (K (U (P y))) < ε / 2 := by
    rw [dist_eq_norm_sub, ← map_sub, ← map_sub, ← map_sub]
    refine (K.le_opNorm _).trans_lt ?_
    rw [show U = evolve T sa h t from rfl, norm_evolve]
    exact hy
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdif ht).trans_eq (add_halves ε))

end QM.Spectral
