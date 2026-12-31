module

public import QM.Coulomb.Escape

/-!
# Exact asymptotic cost of a return, with and without a phase
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open Set

variable (H : HydrogenAtom 3) (x : SpaceDHilbertSpace 3)

/-- A common sequence of times for the bound subspace. In the repulsive
case that subspace is zero, so any sequence escaping to infinity works. -/
def lateTime (N : ℕ) : ℝ :=
  if 0 < H.k then returnTime H N else (N : ℝ)

theorem lateTime_tendsto : Tendsto (lateTime H) atTop atTop := by
  by_cases hk : 0 < H.k
  · rw [show lateTime H = returnTime H by funext; simp [lateTime,hk]]
    exact returnTime_tendsto H hk
  · simp only [show lateTime H = fun n : ℕ => (n:ℝ) by funext; simp [lateTime,hk]]
    exact tendsto_natCast_atTop_atTop

theorem late_bound_return :
    Tendsto (fun N => propagator H (lateTime H N) (boundFilter H x)) atTop
      (𝓝 (boundFilter H x)) := by
  by_cases hk : 0 < H.k
  · simpa only [lateTime, ite_eq_left hk] using bound_recurrence H hk x
  · simp only [repulsive_bound_zero H x (le_of_not_gt hk), map_zero]
    exact tendsto_const_nhds

/-- Saturation along the common bound-state return sequence. -/
theorem late_return_limit :
    Tendsto (fun N => ‖propagator H (lateTime H N) x - x‖ ^ 2) atTop
      (𝓝 (2 * ‖continuumFilter H x‖ ^ 2)) := by
  have hb := (tendsto_iff_norm_sub_tendsto_zero.mp (late_bound_return H x)).pow 2
  have hc := (continuum_amplitude_decay H x).comp
    ((lateTime_tendsto H).mono_right atTop_le_cocompact)
  have hs := hb.add ((hc.re.const_mul (2:ℝ)).const_sub (2 * ‖continuumFilter H x‖ ^ 2))
  simp only [zero_pow (by decide : 2 ≠ 0), map_zero, zero_add, mul_zero, sub_zero,
    Function.comp_apply, RCLike.re_eq_complex_re] at hs
  refine hs.congr' (Eventually.of_forall fun N => ?_)
  simpa only [map_one, one_mul, one_smul] using
    (return_error_split H x (lateTime H N) (norm_one (α := ℂ))).symm

/-- Exact lower limit as time tends to positive infinity. -/
theorem return_liminf :
    liminf (fun t => ‖propagator H t x - x‖ ^ 2) atTop = 2 * ‖continuumFilter H x‖ ^ 2 := by
  apply le_antisymm
  · apply liminf_le_of_le (hf := ⟨0,show ∀ᶠ t : ℝ in atTop, 0 ≤ ‖propagator H t x - x‖ ^ 2
      from Eventually.of_forall fun t => sq_nonneg _⟩)
    intro b hb
    exact ge_of_tendsto (late_return_limit H x) ((lateTime_tendsto H).eventually hb)
  · apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    apply le_liminf_of_le (hf := isCoboundedUnder_ge_of_le _ (x := (‖x‖ + ‖x‖) ^ 2) ?_)
    · filter_upwards [(late_return_lower H x ha).filter_mono atTop_le_cocompact] with t ht
      simpa only [one_smul] using (ht 1 norm_one).le
    · intro t
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [propagator,Spectral.norm_evolve] using norm_sub_le (propagator H t x) x

theorem bound_iff_no_continuum :
    boundFilter H x = x ↔ continuumFilter H x = 0 := by
  have he := filter_decomposition H x
  constructor
  · intro hb
    rw [hb] at he
    exact add_eq_left.mp he
  · intro hc
    rwa [hc,add_zero] at he

/-- Approximate ray recurrence has exactly the same criterion as vector
recurrence. No domain or smoothness assumption is needed. -/
theorem ray_recurrence_iff :
    (∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, T < t ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖propagator H t x - z • x‖ < ε) ↔ boundFilter H x = x := by
  constructor
  · intro h
    rw [bound_iff_no_continuum]
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    have he := late_return_lower H x (show ‖continuumFilter H x‖ ^ 2 <
      2 * ‖continuumFilter H x‖ ^ 2 by nlinarith)
    obtain ⟨T,hT⟩ := eventually_atTop.mp (he.filter_mono atTop_le_cocompact)
    obtain ⟨t,ht,z,hz,he'⟩ := h T _ hp
    exact (hT t ht.le z hz).not_ge (pow_le_pow_left₀ (norm_nonneg _) he'.le _)
  · intro hb T ε he
    have h := late_bound_return H x
    rw [hb] at h
    obtain ⟨N,ht,hn⟩ := (((lateTime_tendsto H).eventually (eventually_gt_atTop T)).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp h).eventually (gt_mem_nhds he))).exists
    exact ⟨_,ht,1,norm_one,by rw [one_smul]; exact hn⟩

end QM.Coulomb
