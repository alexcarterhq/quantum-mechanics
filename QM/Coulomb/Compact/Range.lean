module

public import QM.Coulomb.Graph
import Mathlib.Tactic.Positivity

/-!
# Closed range from compactness of approximate null vectors

For a closed operator on a Hilbert space it suffices that any bounded
sequence with images tending to zero have a convergent subsequence. This
gives a lower bound off the kernel, a closed range and a finite-dimensional
kernel. No injectivity assumption is needed.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open Filter
open scoped InnerProductSpace Topology

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {T : X →ₗ.[ℂ] X}

/-- Compactness of the approximate null vectors in the closed unit ball. -/
def CompactAtZero (T : X →ₗ.[ℂ] X) : Prop :=
  ∀ u : ℕ → T.domain, (∀ n, ‖(u n : X)‖ ≤ 1) →
    Tendsto (fun n => T (u n)) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => (u (φ n) : X))

theorem shift_closed (hT : T.IsClosed) (z : ℂ) : (T - z • 1).IsClosed := by
  let F : X × X → X × X := fun p => (p.1, p.2 + z • p.1)
  have hc : Continuous F := continuous_fst.prodMk
    (continuous_snd.add (continuous_fst.const_smul z))
  have he : ((T - z • 1).graph : Set (X × X)) = F ⁻¹' (T.graph : Set (X × X)) := by
    ext p
    change p ∈ (T - z • 1).graph ↔ F p ∈ T.graph
    rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      let v : T.domain := ⟨u.val, u.property.1⟩
      refine ⟨v, hu, ?_⟩
      change T v - z • (u : X) = p.2 at h
      change T v = p.2 + z • p.1
      rw [← hu]
      exact sub_eq_iff_eq_add.mp h
    · rintro ⟨u, hu, h⟩
      refine ⟨⟨u.val, u.property, Submodule.mem_top⟩, hu, ?_⟩
      change (u : X) = p.1 at hu
      change T u = p.2 + z • p.1 at h
      change T u - z • (u : X) = p.2
      rw [hu, h, add_sub_cancel_right]
  rw [LinearPMap.IsClosed, he]
  exact IsClosed.preimage hc hT

theorem ker_closed (hT : T.IsClosed) : IsClosed (T.ker : Set X) := by
  have he : (T.ker : Set X) = (fun x => (x, (0 : X))) ⁻¹' (T.graph : Set (X × X)) := by
    ext x
    change x ∈ T.ker ↔ (x, (0 : X)) ∈ T.graph
    rw [LinearPMap.mem_ker_iff, LinearPMap.mem_graph_iff]
    simp only [eq_comm]
  rw [he]
  exact IsClosed.preimage (continuous_id.prodMk continuous_const) hT

variable [CompleteSpace X]

/-- Inverting on the orthogonal complement of the kernel has finite norm. -/
theorem CompactAtZero.inverse_bound (hc : CompactAtZero T) (hT : T.IsClosed) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : T.domain, (u : X) ∈ T.kerᗮ → ‖(u : X)‖ ≤ C * ‖T u‖ := by
  by_contra! hn
  have h (n : ℕ) : ∃ u : T.domain, (u : X) ∈ T.kerᗮ ∧ ‖(u : X)‖ = 1 ∧
      ‖T u‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨v, hv, h⟩ := hn ((n : ℝ) + 1) (by positivity)
    have hp : 0 < ‖(v : X)‖ := lt_of_le_of_lt (by positivity) h
    refine ⟨((‖(v : X)‖ : ℂ)⁻¹) • v, T.kerᗮ.smul_mem _ hv, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
    rw [LinearPMap.map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hp.le, inv_mul_eq_div, div_lt_div_iff₀ hp (by positivity), one_mul,
      mul_comm]
    exact h
  choose u hu h1 h2 using h
  have ht : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun n => (h2 n).le))
  obtain ⟨φ, hφ, hs⟩ := hc u (fun n => (h1 n).le) ht
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs
  obtain ⟨hdom, he⟩ := closed_graph_limit hT (v := fun n => u (φ n)) hx
    (ht.comp hφ.tendsto_atTop)
  have hk : x ∈ T.ker := LinearPMap.mem_ker_iff.mpr ⟨⟨x, hdom⟩, rfl, he⟩
  have ho : x ∈ T.kerᗮ := T.ker.isClosed_orthogonal.mem_of_tendsto hx
    (Eventually.of_forall fun n => hu (φ n))
  have hz := Submodule.disjoint_def.mp T.ker.orthogonal_disjoint x hk ho
  have he1 : ‖x‖ = 1 := tendsto_nhds_unique hx.norm
    (tendsto_const_nhds.congr fun n => (h1 (φ n)).symm)
  simp only [hz, norm_zero, zero_ne_one] at he1

/-- Removing a kernel component leaves the image unchanged. -/
theorem reduced_preimage (hT : T.IsClosed) {y : X} (hy : y ∈ T.toFun.range) :
    ∃ u : T.domain, (u : X) ∈ T.kerᗮ ∧ T u = y := by
  have : IsClosed (T.ker : Set X) := ker_closed hT
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
  let k := T.ker.orthogonalProjectionOnto (v : X)
  let w := Submodule.inclusion (LinearPMap.ker_le_domain (f := T)) k
  have hw : T w = 0 := LinearPMap.coe_mem_ker_iff.mp k.property
  refine ⟨v - w, Submodule.sub_starProjection_mem_orthogonal _, ?_⟩
  rw [LinearPMap.map_sub, hw, sub_zero]
  rfl

/-- A closed operator with compact approximate null vectors has closed range. -/
theorem CompactAtZero.closed_range (hc : CompactAtZero T) (hT : T.IsClosed) :
    IsClosed (T.toFun.range : Set X) := by
  obtain ⟨C, _, hb⟩ := hc.inverse_bound hT
  apply IsSeqClosed.isClosed
  intro y z hy hz
  choose u hu he using fun n => reduced_preimage hT (hy n)
  have hs : CauchySeq (fun n => (u n : X)) := by
    have ht := (cauchySeq_iff_tendsto_dist_atTop_0.mp hz.cauchySeq).const_mul C
    rw [mul_zero] at ht
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) (fun ij => ?_)
    have h := hb (u ij.1 - u ij.2) (T.kerᗮ.sub_mem (hu _) (hu _))
    rw [Submodule.coe_sub, LinearPMap.map_sub, he, he] at h
    simpa only [dist_eq_norm] using h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs
  obtain ⟨hd, ha⟩ := closed_graph_limit hT (v := u) hx (hz.congr fun n => (he n).symm)
  exact ⟨⟨x, hd⟩, ha⟩

/-- In particular the unit ball of the exact kernel is compact. -/
theorem CompactAtZero.finite_kernel (hc : CompactAtZero T) (hT : T.IsClosed) :
    FiniteDimensional ℂ T.ker := by
  apply FiniteDimensional.of_isCompact_closedBall ℂ zero_lt_one (c := (0 : T.ker))
  apply IsSeqCompact.isCompact
  intro x hx
  let u := fun n => Submodule.inclusion (LinearPMap.ker_le_domain (f := T)) (x n)
  have hu (n : ℕ) : ‖(u n : X)‖ ≤ 1 := by
    have h := Metric.mem_closedBall.mp (hx n)
    rw [dist_zero_right] at h
    exact h
  have ht : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (LinearPMap.coe_mem_ker_iff.mp (x n).property).symm
  obtain ⟨φ, hφ, hs⟩ := hc u hu ht
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hs
  have hk : z ∈ T.ker := (ker_closed hT).mem_of_tendsto hz
    (Eventually.of_forall fun n => (x (φ n)).property)
  have hlim : Tendsto (x ∘ φ) atTop (𝓝 (⟨z, hk⟩ : T.ker)) :=
    tendsto_subtype_rng.mpr hz
  exact ⟨_, Metric.isClosed_closedBall.mem_of_tendsto hlim
    (Eventually.of_forall fun n => hx (φ n)), φ, hφ, hlim⟩

end QM.Coulomb.Compact

end
