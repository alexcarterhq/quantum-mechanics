module

public import QM.Coulomb.Periods

/-!
# Quantum recurrence below ionization

One sequence of times, independent of the vector, brings every bound
vector back to itself in the strong topology. No regularity, finite
level cutoff, or assumed decay rate for the coefficients is required.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics Constants Filter
open scoped Topology

variable (H : HydrogenAtom 3)

/-- The principal levels with physical principal quantum number at most N. -/
def partialBound (N : ℕ) : SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3 :=
  ∑ n ∈ Finset.range N, levelFilter H n

theorem partialBound_apply (N : ℕ) (x : SpaceDHilbertSpace 3) :
    partialBound H N x = ∑ n ∈ Finset.range N, levelFilter H n x := by
  let A : (SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3) →+ SpaceDHilbertSpace 3 :=
    { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum A _ _

theorem partialBound_tendsto (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    Tendsto (fun N => partialBound H N x) atTop (𝓝 (boundFilter H x)) := by
  simp_rw [partialBound_apply]
  exact (bound_hasSum H hk x).tendsto_sum_nat

theorem partialBound_return (hk : 0 < H.k) (N : ℕ) (x : SpaceDHilbertSpace 3) :
    propagator H (returnTime H N) (partialBound H N x) = partialBound H N x := by
  rw [partialBound_apply, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [level_phase, phase_return H hk (Finset.mem_range.mp hn), one_smul]

theorem recurrence_error (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) (N : ℕ) :
    ‖propagator H (returnTime H N) (boundFilter H x) - boundFilter H x‖ ≤
      2 * ‖partialBound H N x - boundFilter H x‖ := by
  have h : ‖propagator H (returnTime H N) (boundFilter H x) - partialBound H N x‖ =
      ‖partialBound H N x - boundFilter H x‖ := by
    conv_lhs => rhs; rhs; rw [← partialBound_return H hk N x]
    rw [← map_sub, propagator, Spectral.norm_evolve, norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (partialBound H N x) _).trans
    (by rw [h, two_mul])

/-- Squared norm error is at most four times the omitted bound weight. -/
theorem recurrence_probability (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) (N : ℕ) :
    ‖propagator H (returnTime H N) (boundFilter H x) - boundFilter H x‖ ^ 2 ≤
      4 * ((energyMeasure H x).real (Set.Iio 0) -
        ∑ n ∈ Finset.range N, ‖levelFilter H n x‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (recurrence_error H hk x N) 2
  rw [mul_pow, partialBound_apply, bound_truncation H hk] at h
  norm_num at h
  exact h

/-- The same increasing-resolution times work for every bound component. -/
theorem bound_recurrence (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    Tendsto (fun N => propagator H (returnTime H N) (boundFilter H x))
      atTop (𝓝 (boundFilter H x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (recurrence_error H hk x) ?_
  simpa only [mul_zero] using
    (tendsto_iff_norm_sub_tendsto_zero.mp (partialBound_tendsto H hk x)).const_mul (2 : ℝ)

theorem arbitrarily_late_return (hk : 0 < H.k) (x : SpaceDHilbertSpace 3)
    (hb : boundFilter H x = x) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, T < t ∧ ‖propagator H t x - x‖ < ε := by
  have h := bound_recurrence H hk x
  rw [hb] at h
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp h).eventually (gt_mem_nhds hε)
  obtain ⟨N,ht,hn⟩ := ((returnTime_tendsto H hk).eventually (eventually_gt_atTop T) |>.and he).exists
  exact ⟨_,ht,hn⟩

end QM.Coulomb
