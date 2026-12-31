module

public import QM.Coulomb.LocalDecay

/-!
# Spatial localization of all negative-energy Coulomb states, uniformly in time
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open WaveOperators Metric
local notation "X" => SpaceDHilbertSpace 3

/-- The aperture is open and its complement includes the boundary. -/
abbrev outside (R : ℝ) : X →L[ℂ] X :=
  detector (s := (ball 0 R)ᶜ) measurableSet_ball.compl

theorem mass_exhaustion (x : X) :
    Tendsto (fun R : ℝ => (density x).real (ball 0 R)) atTop (𝓝 (‖x‖ ^ 2)) := by
  have hm : Monotone (fun R : ℝ => ball (0 : Space 3) R) :=
    fun _ _ h => ball_subset_ball h
  have ht := tendsto_measure_iUnion_atTop (μ := density x) hm
  have hu : (⋃ R : ℝ, ball (0 : Space 3) R) = Set.univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    exact fun y => ⟨dist y 0 + 1,mem_ball.mpr (lt_add_one _)⟩
  rw [hu] at ht
  rw [← density_mass]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

theorem outside_sq (x : X) (R : ℝ) :
    ‖outside R x‖ ^ 2 = ‖x‖ ^ 2 - (density x).real (ball 0 R) := by
  rw [outside, detector_weight, measureReal_compl measurableSet_ball, density_mass]

theorem outside_tendsto (x : X) :
    Tendsto (fun R : ℝ => ‖outside R x‖) atTop (𝓝 0) := by
  have ht := ((mass_exhaustion x).const_sub (‖x‖ ^ 2)).sqrt
  rw [sub_self,Real.sqrt_zero] at ht
  simpa only [← outside_sq, Real.sqrt_sq (norm_nonneg _)] using ht

variable (H : HydrogenAtom 3) (x : X)

theorem partial_outside (N : ℕ) (t R : ℝ) :
    ‖outside R (propagator H t (partialBound H N x))‖ ≤
      ∑ n ∈ Finset.range N, ‖outside R (levelFilter H n x)‖ := by
  rw [partialBound_apply,map_sum,map_sum]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
  rw [level_phase,map_smul,norm_smul,Spectral.phase_norm,one_mul]

/-- One radius controls all times, even for infinite superpositions
and without a finite position moment. -/
theorem bound_tight {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ t : ℝ, ‖outside R (propagator H t (boundFilter H x))‖ < ε := by
  by_cases hk : 0 < H.k
  · have hout := tendsto_iff_norm_sub_tendsto_zero.mp (partialBound_tendsto H hk x)
    obtain ⟨N,hn⟩ := (hout.eventually (gt_mem_nhds (half_pos hε))).exists
    have hf : Tendsto (fun R => ∑ n ∈ Finset.range N, ‖outside R (levelFilter H n x)‖)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum (Finset.range N) fun n _ => outside_tendsto (levelFilter H n x))
    filter_upwards [hf.eventually (gt_mem_nhds (half_pos hε))] with R hR
    intro t
    let v := outside R (propagator H t (partialBound H N x))
    have he : ‖v - outside R (propagator H t (boundFilter H x))‖ < ε / 2 := by
      unfold v
      rw [← map_sub, ← map_sub]
      refine (detector_le _ _).trans_lt ?_
      rw [propagator,Spectral.norm_evolve]
      exact hn
    have hu : ‖v‖ < ε/2 := (partial_outside H x N t R).trans_lt hR
    have ha := norm_sub_le v (v - outside R (propagator H t (boundFilter H x)))
    rw [sub_sub_cancel] at ha
    exact ha.trans_lt ((add_lt_add hu he).trans_eq (add_halves ε))
  filter_upwards with R t
  rw [repulsive_bound_zero H x (le_of_not_gt hk),map_zero,map_zero,norm_zero]
  exact hε

end QM.Coulomb
