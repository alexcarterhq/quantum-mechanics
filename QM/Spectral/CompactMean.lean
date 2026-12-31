module

public import QM.Spectral.PhaseMean

/-!
# Weak mean-square decay on a precompact range
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite family of probes controls the norm on any totally
bounded set up to a prescribed squared error. -/
theorem finite_probe_bound {S : Set H} (hs : TotallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset H, ∀ x ∈ S, ‖x‖ ^ 2 ≤ ε/2 + 4/ε * ∑ y ∈ F, ‖⟪y,x⟫_ℂ‖ ^ 2 := by
  classical
  obtain ⟨s,hs,he⟩ := Metric.totallyBounded_iff.mp hs _ (Real.sqrt_pos.mpr
    (show 0 < ε/4 by positivity))
  refine ⟨hs.toFinset,fun x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (he hx)
  have hb : ‖y-x‖ ^ 2 < ε/4 := by
    rw [← dist_eq_norm_sub,dist_comm,← Real.sq_sqrt (show 0 ≤ ε/4 by positivity)]
    exact pow_lt_pow_left₀ (Metric.mem_ball.mp hd) dist_nonneg (by decide : 2 ≠ 0)
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re] at hb
  have hu : ‖x‖ ^ 2 ≤ ε/4 + 2*‖⟪y,x⟫_ℂ‖ := by
    linarith only [hb,sq_nonneg ‖y‖,Complex.re_le_norm ⟪y,x⟫_ℂ]
  have hi : 2*‖⟪y,x⟫_ℂ‖ ≤ ε/4 + 4/ε * ‖⟪y,x⟫_ℂ‖ ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (ε-4*‖⟪y,x⟫_ℂ‖)]
  have ht := Finset.single_le_sum (f := fun z => ‖⟪z,x⟫_ℂ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (hs.mem_toFinset.mpr hy)
  exact le_trans (by linarith only [hu,hi] : ‖x‖ ^ 2 ≤ ε/2 + 4/ε * ‖⟪y,x⟫_ℂ‖ ^ 2)
    (by gcongr)

theorem compact_mean_decay {f : ℝ → H} (hf : Continuous f)
    (hs : TotallyBounded (range f))
    (hw : ∀ y, Tendsto (timeMean (fun t => ‖⟪y,f t⟫_ℂ‖ ^ 2)) (cocompact ℝ) (𝓝 0)) :
    Tendsto (timeMean (fun t => ‖f t‖ ^ 2)) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · exact Eventually.of_forall fun T => ha.trans_le (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨F,hF⟩ := finite_probe_bound hs hε
  let p := fun y t => ‖⟪y,f t⟫_ℂ‖ ^ 2
  have ht : Tendsto (fun T => ∑ y ∈ F, timeMean (p y) T) (cocompact ℝ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F (fun y _ => hw y)
  have hb := (ht.const_mul (4/ε)).const_add (ε/2)
  rw [mul_zero,add_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds (half_lt_self hε))] with T hT
  refine lt_of_le_of_lt ?_ hT
  have hi (y : H) (_ : y ∈ F) : Integrable (fun u => p y (T*u)) window :=
    (show Continuous (fun u => p y (T*u)) by unfold p; fun_prop).integrableOn_Ioc
  have h0 : Integrable (fun u => ‖f (T*u)‖ ^ 2) window :=
    (show Continuous (fun u => ‖f (T*u)‖ ^ 2) by fun_prop).integrableOn_Ioc
  have h1 := (integrable_const (μ := window) (ε/2)).add
    ((integrable_finsetSum F hi).const_mul (4/ε))
  have h := integral_mono h0 h1 (fun u => hF _ (mem_range_self (T*u)))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) ((integrable_finsetSum F hi).const_mul _),
    integral_const_mul, integral_finsetSum _ hi] at h
  simpa only [timeMean,integral_const,probReal_univ,one_smul] using h

end QM.Spectral
