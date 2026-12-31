module

public import QM.Spectral.OrbitCriterion
import Mathlib.Tactic.Linarith

/-!
# Uniform recurrence of bound states
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

theorem orbit_dist (x : H) (s t : ℝ) :
    dist (evolve T sa h t x) (evolve T sa h s x) =
      ‖evolve T sa h (t-s) x - x‖ := by
  have he : evolve T sa h s (evolve T sa h (t-s) x) = evolve T sa h t x := by
    change (evolve T sa h s * evolve T sa h (t-s)) x = _
    rw [← evolve_add,add_sub_cancel]
  rw [dist_eq_norm,← he,← map_sub,norm_evolve]

/-- Each tolerance has a finite waiting time, independent of the starting
date. This is stronger than return along an unbounded sequence of times. -/
def UniformReturn (x : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ t ∈ Icc a (a+L),
    ‖evolve T sa h t x - x‖ < ε

theorem point_recurrent {x : H} (hx : x ∈ pointSpace T sa) : UniformReturn T sa h x := by
  intro ε hε
  obtain ⟨s,hs,hf,hc⟩ := Metric.finite_approx_of_totallyBounded (point_orbit T sa h hx) ε hε
  have : Finite s := hf.to_subtype
  choose u hu using fun y : s => hs y.property
  obtain ⟨B,hB⟩ := (finite_range fun y : s => |u y|).bddAbove
  let M := |B| + 1
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M + M,add_pos hm hm,fun a => ?_⟩
  obtain ⟨y,hy,ht⟩ := mem_iUnion₂.mp (hc (mem_range_self (a+M)))
  let b : s := ⟨y,hy⟩
  have hb := abs_le.mp ((hB (mem_range_self b)).trans (show B ≤ M by
    unfold M
    linarith [le_abs_self B]))
  refine ⟨a + M - u b,⟨by linarith [hb.2],by linarith [hb.1]⟩,?_⟩
  rw [← orbit_dist,show evolve T sa h (u b) x = y from hu b]
  exact Metric.mem_ball.mp ht

theorem recurrent_orbit {x : H} (hx : UniformReturn T sa h x) :
    TotallyBounded (range fun t => evolve T sa h t x) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨L,_,hL⟩ := hx _ (half_pos hε)
  have hc := (isCompact_Icc (a := -L) (b := 0)).image (strong_continuity T sa h x)
  obtain ⟨s,hs,hc⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded _ (half_pos hε)
  refine ⟨s,hs,?_⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := hL a
  have hm : a - t ∈ Icc (-L) 0 := ⟨by linarith,by linarith⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hc (mem_image_of_mem _ hm))
  refine mem_iUnion₂.mpr ⟨y,hy,Metric.mem_ball.mpr ?_⟩
  have hd : dist (evolve T sa h a x) (evolve T sa h (a-t) x) < ε/2 := by
    rw [orbit_dist,sub_sub_cancel]
    exact he
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hd (Metric.mem_ball.mp hy')).trans_eq (add_halves ε))

theorem uniformReturn_iff (x : H) :
    UniformReturn T sa h x ↔ x ∈ pointSpace T sa :=
  ⟨fun hx => (point_orbit_iff T sa h x).mp (recurrent_orbit T sa h hx), point_recurrent T sa h⟩

end QM.Spectral
