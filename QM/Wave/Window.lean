/-
Sharp measurements on the line.
-/
module

public import QM.Wave.Flow
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Sharp position detectors

An ideal detector for a measurable region acts on a wavefunction by restricting
it to that region. These operators are orthogonal projections, countably
additive in the strong operator topology. The last example exhibits the failure
of the stronger norm-convergence requirement for a growing sequence of windows.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace QM.Wave

variable {s r : Set ℝ}

/-- Restrict an L² amplitude to the accepted event. -/
def restrictState (hs : MeasurableSet s) (ψ : Hilbert) : Hilbert :=
  ((Lp.memLp ψ).indicator hs.nullMeasurableSet).toLp (s.indicator ψ)

theorem restrictState_ae (hs : MeasurableSet s) (ψ : Hilbert) :
    restrictState hs ψ =ᵐ[volume] s.indicator ψ :=
  MemLp.coeFn_toLp _

theorem norm_restrictState_le (hs : MeasurableSet s) (ψ : Hilbert) :
    ‖restrictState hs ψ‖ ≤ ‖ψ‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrictState_ae hs ψ] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

/-- Linearity of filtering, before any conditional renormalization. -/
def restrictLinear (hs : MeasurableSet s) : Hilbert →ₗ[ℂ] Hilbert where
  toFun := restrictState hs
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [restrictState_ae hs (ψ + φ), Lp.coeFn_add ψ φ,
      Lp.coeFn_add (restrictState hs ψ) (restrictState hs φ), restrictState_ae hs ψ,
      restrictState_ae hs φ] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.add_apply, h₄, h₅]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, h₂, Pi.add_apply]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [restrictState_ae hs (c • ψ), Lp.coeFn_smul c ψ,
      Lp.coeFn_smul c (restrictState hs ψ), restrictState_ae hs ψ] with x h₁ h₂ h₃ h₄
    by_cases hx : x ∈ s <;> simp [h₁, h₂, h₃, h₄, hx]

/-- The detector projection for a measurable event, in its diagonal representation. -/
def window (hs : MeasurableSet s) : Hilbert →L[ℂ] Hilbert :=
  (restrictLinear hs).mkContinuous 1 fun ψ => by
    rw [one_mul]
    exact norm_restrictState_le hs ψ

theorem window_ae (hs : MeasurableSet s) (ψ : Hilbert) :
    window hs ψ =ᵐ[volume] s.indicator ψ := restrictState_ae hs ψ

theorem window_univ : window (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)) = 1 := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [one_apply_eq_self]
  apply Lp.ext
  simpa only [indicator_univ] using window_ae MeasurableSet.univ ψ

theorem window_mul (hs : MeasurableSet s) (hr : MeasurableSet r) (ψ : Hilbert) :
    window hs (window hr ψ) = window (hs.inter hr) ψ := by
  apply Lp.ext
  filter_upwards [window_ae hs (window hr ψ), window_ae hr ψ, window_ae (hs.inter hr) ψ]
    with x h₁ h₂ h₃
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ r <;> simp [h₁, h₂, h₃, hx, hy]

theorem window_idempotent (hs : MeasurableSet s) (ψ : Hilbert) :
    window hs (window hs ψ) = window hs ψ := by
  apply Lp.ext
  filter_upwards [window_ae hs (window hs ψ), window_ae hs ψ] with x h₁ h₂
  by_cases hx : x ∈ s <;> simp [h₁, h₂, hx]

theorem window_inner (hs : MeasurableSet s) (ψ φ : Hilbert) :
    ⟪window hs ψ, φ⟫ = ⟪ψ, window hs φ⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [window_ae hs ψ, window_ae hs φ] with x hψ hφ
  by_cases hx : x ∈ s <;> simp [hψ, hφ, hx]

/-- A sharp event is represented by an orthogonal projection. -/
theorem window_projection (hs : MeasurableSet s) : IsStarProjection (window hs) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (window_inner hs)⟩
  exact ContinuousLinearMap.ext (window_idempotent hs)

/-- The projected norm recovers the Born measure of the event. -/
theorem window_norm_sq (hs : MeasurableSet s) (ψ : Hilbert) :
    ‖window hs ψ‖ ^ 2 = (born ψ).real s := by
  rw [← born_mass, born_real (Lp.memLp _) MeasurableSet.univ, setIntegral_univ,
    born_real (Lp.memLp _) hs, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [window_ae hs ψ] with k hk
  by_cases hx : k ∈ s <;> simp [hk, hx]

section Countable

variable {A : ℕ → Set ℝ}

theorem sum_window_ae (hA : ∀ n, MeasurableSet (A n))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (ψ : Hilbert) (F : Finset ℕ) :
    (∑ i ∈ F, window (hA i) ψ) =ᵐ[volume] (⋃ i ∈ F, A i).indicator ψ := by
  have hfinite : ∀ᵐ k ∂volume, ∀ i ∈ F, window (hA i) ψ k = (A i).indicator ψ k :=
    (eventually_all_finset F).mpr fun i _ => window_ae (hA i) ψ
  have hdis : (F : Set ℕ).PairwiseDisjoint A := fun _ _ _ _ hij => hd hij
  filter_upwards [Lp.coeFn_fun_finsetSum F (fun i => window (hA i) ψ), hfinite]
    with k hk h
  rw [hk, Finset.indicator_biUnion_apply F A hdis]
  exact Finset.sum_congr rfl h

/-- Countable additivity holds in Hilbert norm after acting on each vector. -/
theorem window_hasSum (hA : ∀ n, MeasurableSet (A n))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (ψ : Hilbert) :
    HasSum (fun n => window (hA n) ψ) (window (MeasurableSet.iUnion hA) ψ) := by
  change Tendsto (fun F : Finset ℕ => ∑ i ∈ F, window (hA i) ψ) atTop
    (𝓝 (window (MeasurableSet.iUnion hA) ψ))
  refine tendsto_of_dominated (fun F => (⋃ i ∈ F, A i).indicator ψ) (Lp.memLp ψ)
    (Eventually.of_forall (sum_window_ae hA hd ψ)) ?_ ?_
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun k =>
      norm_indicator_le_norm_self ψ k
  · filter_upwards [window_ae (MeasurableSet.iUnion hA) ψ] with k hk
    rw [hk]
    refine tendsto_const_nhds.congr' ?_
    by_cases ha : k ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      filter_upwards [eventually_finset_mem_atTop i] with F hF
      have hb : k ∈ ⋃ j ∈ F, A j := mem_iUnion₂.mpr ⟨i, hF, hi⟩
      rw [indicator_of_mem ha, indicator_of_mem hb]
    · filter_upwards with F
      have hb : k ∉ ⋃ i ∈ F, A i := by
        intro h
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
        exact ha (mem_iUnion.mpr ⟨i, hi⟩)
      rw [indicator_of_notMem ha, indicator_of_notMem hb]

end Countable

/-- A position detector whose aperture grows to cover the entire line. -/
def centeredWindow (n : ℕ) : Hilbert →L[ℂ] Hilbert :=
  window (measurableSet_Icc (a := -(n : ℝ)) (b := (n : ℝ)))

/-- Each fixed state is approximated in norm by restriction to the growing windows. -/
theorem centeredWindow_strong (ψ : Hilbert) :
    Tendsto (fun n => centeredWindow n ψ) atTop (𝓝 ψ) := by
  refine tendsto_of_dominated
    (fun n : ℕ => (Icc (-(n : ℝ)) (n : ℝ)).indicator ψ) (Lp.memLp ψ)
    (Eventually.of_forall fun _ => window_ae measurableSet_Icc ψ)
    (Eventually.of_forall fun _ => Eventually.of_forall fun k =>
      norm_indicator_le_norm_self ψ k) ?_
  refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |k|
  filter_upwards [eventually_ge_atTop n] with m hm
  have hkm : |k| ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr hm)
  have h : k ∈ Icc (-(m : ℝ)) (m : ℝ) := abs_le.mp hkm
  rw [indicator_of_mem h]

/-- A unit vector supported just outside the aperture witnesses a uniform gap. -/
theorem centeredWindow_gap (n : ℕ) : 1 ≤ ‖centeredWindow n - 1‖ := by
  let a : ℝ := n + 1
  have hs : MeasurableSet (Icc a (a + 1)) := measurableSet_Icc
  let φ : Hilbert := indicatorConstLp 2 hs isCompact_Icc.measure_ne_top (1 : ℂ)
  have hφ : ‖φ‖ = 1 := by
    unfold φ
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right zero_le_one), add_sub_cancel_left]
    simp
  have hre : φ =ᵐ[volume] (Icc a (a + 1)).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hzero : centeredWindow n φ = 0 := by
    apply Lp.ext
    unfold centeredWindow
    filter_upwards [window_ae (measurableSet_Icc (a := -(n : ℝ)) (b := (n : ℝ))) φ,
      hre, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with k hk hv hz
    by_cases hm : k ∈ Icc (-(n : ℝ)) (n : ℝ)
    · have hx : k ∉ Icc a (a + 1) := fun h =>
        (not_le.mpr (lt_add_one (n : ℝ))) (h.1.trans hm.2)
      rw [hk, hz]
      simp [hm, hv, hx]
    · rw [hk, hz]
      simp [hm]
  have h := (centeredWindow n - 1).le_opNorm φ
  simpa only [_root_.sub_apply, one_apply_eq_self,
    hzero, zero_sub, norm_neg, hφ, mul_one] using h

/-- Spectral projections on the line do not generally converge in operator norm. -/
theorem centeredWindow_not_norm : ¬ Tendsto centeredWindow atTop (𝓝 1) := by
  intro h
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp h).eventually
    (gt_mem_nhds zero_lt_one)).exists
  exact not_lt.mpr (centeredWindow_gap n) hn

end QM.Wave

end
