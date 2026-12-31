module

public import QM.Lindblad.Relaxation.Undamped

/-!
# A common time of strict contraction

On the centered unit sphere, the closed sets on which the stationary
quadratic form has not decreased by time t are nested. Their intersection
is empty. Compactness therefore gives a common finite contraction time.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

def centeredSphere (ρ : MState d) : Set (Mat d) :=
  {X | ‖X‖ = 1} ∩ {X | (ρ.m * X).trace = 0}

theorem centeredSphere_compact (ρ : MState d) : IsCompact (centeredSphere ρ) := by
  have ht : Continuous (fun X : Mat d => (ρ.m * X).trace) := by fun_prop
  have hs : IsCompact {X : Mat d | ‖X‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : Mat d) 1
  exact hs.inter_right (isClosed_eq ht continuous_const)

theorem centeredSphere_ne {ρ : MState d} {X : Mat d} (hx : X ∈ centeredSphere ρ) : X ≠ 0 := by
  intro hz
  have h : ‖X‖ = 1 := hx.1
  rw [hz, norm_zero] at h
  exact zero_ne_one h

theorem centeredSphere_normalize {ρ : MState d} {X : Mat d}
    (hx : (ρ.m * X).trace = 0) (hne : X ≠ 0) : ‖X‖⁻¹ • X ∈ centeredSphere ρ := by
  constructor
  · change ‖‖X‖⁻¹ • X‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  change (ρ.m * (‖X‖⁻¹ • X)).trace = 0
  rw [mul_smul_comm, Matrix.trace_smul, hx, smul_zero]

theorem quadratic_base {ρ : MState d} (hp : ρ.m.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Mat d, (ρ.m * B).trace = 0 → c * ‖B‖ ^ 2 ≤ quadratic ρ B := by
  have hm : ∃ c : ℝ, 0 < c ∧ ∀ B ∈ centeredSphere ρ, c ≤ quadratic ρ B := by
    by_cases he : (centeredSphere ρ).Nonempty
    · obtain ⟨X,hX,h⟩ := (centeredSphere_compact ρ).exists_isMinOn he
        (quadratic_continuous ρ).continuousOn
      exact ⟨_, quadratic_pos hp (centeredSphere_ne hX), fun _ hb => h hb⟩
    exact ⟨1, one_pos, fun B hB => (he ⟨B,hB⟩).elim⟩
  obtain ⟨c,hc,hm⟩ := hm
  refine ⟨c,hc,fun B hb => ?_⟩
  by_cases h : B = 0
  · simp [h, quadratic]
  have hle := hm _ (centeredSphere_normalize hb h)
  rw [quadratic_scale, inv_pow, ← div_eq_inv_mul] at hle
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr h) _)).mp hle

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

theorem observable_continuous (t : ℝ) : Continuous (M.observable t) :=
  (MatrixMap.dual (M.flow t).toLinearMap).continuous_of_finiteDimensional

theorem strict_time {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) :
    ∃ T : ℝ, 0 < T ∧ ∀ B ∈ centeredSphere ρ, quadratic ρ (M.observable T B) < quadratic ρ B := by
  let K (t : ℝ≥0) := centeredSphere ρ ∩
    {B | quadratic ρ B ≤ quadratic ρ (M.observable t B)}
  have hk (t : ℝ≥0) : IsCompact (K t) :=
    (centeredSphere_compact ρ).inter_right
      (isClosed_le (quadratic_continuous ρ) ((quadratic_continuous ρ).comp
        (M.observable_continuous t)))
  have hsub {s t : ℝ≥0} (hst : s ≤ t) : K t ⊆ K s := by
    exact fun X hx => ⟨hx.1,hx.2.trans (M.quadratic_antitone h X hst)⟩
  have hd : Directed (· ⊇ ·) K := fun s t =>
    ⟨max s t, hsub (le_max_left s t), hsub (le_max_right s t)⟩
  by_contra! hn
  have hne (t : ℝ≥0) : (K t).Nonempty := by
    obtain ⟨B,hB,hq⟩ := hn ((t:ℝ)+1) (add_pos_of_nonneg_of_pos t.val_nonneg one_pos)
    exact ⟨B,hB,hq.trans (M.quadratic_antitone h B (le_add_of_nonneg_right zero_le_one))⟩
  obtain ⟨B,hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hne hk (fun t => (hk t).isClosed)
  have hb := Set.mem_iInter.mp hB
  have hb₀ : B ∈ centeredSphere ρ := (hb 0).1
  apply centeredSphere_ne hb₀
  refine M.constant_quadratic_zero h hp hc hb₀.2 fun t ht => ?_
  refine le_antisymm ?_ (hb ⟨t,ht⟩).2
  exact (M.quadratic_antitone h B ht).trans_eq (congrArg (quadratic ρ) (M.observable_zero B))

end Model

end QM.Lindblad
end
