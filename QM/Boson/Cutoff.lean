module

public import QM.Boson.Maximal

/-!
# Finite particle sectors and graph convergence

Although each mode is unbounded, finitely many modes imply that there
are only finitely many occupations of a fixed total particle number.
For a matrix which changes that total by a fixed amount, the input and
output cutoffs may be matched exactly. Thus the number-state span is a
graph core, including for operators which grow with particle number.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open Filter

variable {ι : Type*} [Fintype ι]

def grade (n : Occupation ι) : ℕ := ∑ i, n i

@[simp] theorem grade_zero : grade (0 : Occupation ι) = 0 := by simp [grade]

theorem le_grade (n : Occupation ι) (i : ι) : n i ≤ grade n :=
  Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

open scoped Classical in
/-- All configurations containing at most N particles. -/
def levels (ι : Type*) [Fintype ι] (N : ℕ) : Finset (Occupation ι) :=
  (Finset.univ.image (fun n : ι → Fin (N + 1) => fun i => (n i).val)).filter
    (fun n => grade n ≤ N)

@[simp] theorem mem_levels (N : ℕ) (n : Occupation ι) :
    n ∈ levels ι N ↔ grade n ≤ N := by
  classical
  rw [levels, Finset.mem_filter]
  refine and_iff_right_of_imp (fun hn => Finset.mem_image.mpr ?_)
  exact ⟨fun i => ⟨n i, Nat.lt_succ_of_le ((le_grade n i).trans hn)⟩, Finset.mem_univ _, rfl⟩

theorem levels_exhaust : Tendsto (levels ι) atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.sup grade)] with N hN
  intro n hn
  exact (mem_levels N n).mpr ((Finset.le_sup (f := grade) hn).trans hN)

/-- The finite-particle truncation with all occupations up to total N. -/
def cutoff (x : Space ι) (N : ℕ) : core ι := ∑ n ∈ levels ι N, x n • e n

theorem coe_cutoff (x : Space ι) (N : ℕ) :
    (cutoff x N : Space ι) = ∑ n ∈ levels ι N, x n • ket n := by
  simp only [cutoff, Submodule.coe_sum, Submodule.coe_smul, coe_e]

theorem cutoff_apply (x : Space ι) (N : ℕ) (n : Occupation ι) :
    (cutoff x N : Space ι) n = if grade n ≤ N then x n else 0 := by
  rw [coe_cutoff, FunLike.coe_sum, Finset.sum_apply]
  simp [smul_eq_mul]

theorem cutoff_tendsto (x : Space ι) :
    Tendsto (fun N => (cutoff x N : Space ι)) atTop (𝓝 x) := by
  simp only [coe_cutoff]
  exact (sum_kets x).comp levels_exhaust

/-- A homogeneous matrix changes particle number by t − s, without using
truncated subtraction. -/
def Homogeneous (A : CoreOp ι) (s t : ℕ) : Prop :=
  ∀ n m, (A (e n) : Space ι) m ≠ 0 → grade m + s = grade n + t

variable {A B : CoreOp ι} {s t : ℕ}

theorem CorePair.reverse_grade (h : CorePair A B) (ha : Homogeneous A s t) :
    Homogeneous B t s := by
  intro n m hn
  have hp : ⟪(A (e m) : Space ι), (e n : Space ι)⟫_ℂ =
      ⟪(e m : Space ι), (B (e n) : Space ι)⟫_ℂ := h (e m) (e n)
  rw [coe_e, coe_e, inner_ket_right, inner_ket_left] at hp
  refine (ha m n (fun he => hn ?_)).symm
  rw [← hp, he, map_zero]

theorem Homogeneous.cutoff_row (h : Homogeneous B t s) (x : Space ι)
    (N : ℕ) (n : Occupation ι) :
    row B (cutoff x (N + s)) n = if grade n ≤ N + t then row B x n else 0 := by
  by_cases hn : grade n ≤ N + t
  · rw [ite_eq_left hn, row, row, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro m
    by_cases hm : (B (e n) : Space ι) m = 0
    · rw [hm, inner_zero_left, inner_zero_left]
    have hg := h n m hm
    rw [cutoff_apply, ite_eq_left (by omega : grade m ≤ N + s)]
  rw [ite_eq_right hn, row, lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro m
  by_cases hm : (B (e n) : Space ι) m = 0
  · rw [hm, inner_zero_left]
  have hg := h n m hm
  rw [cutoff_apply, ite_eq_right (by omega : ¬grade m ≤ N + s), inner_zero_right]

theorem CorePair.cutoff_eq (h : CorePair A B) (ha : Homogeneous A s t)
    (x : (maximalAdjoint B).domain) (N : ℕ) :
    (A (cutoff x.val (N + s)) : Space ι) =
      (cutoff (maximalAdjoint B x) (N + t) : Space ι) := by
  apply lp.ext
  funext n
  rw [← h.maximal_apply, QM.Boson.maximal_apply, cutoff_apply, QM.Boson.maximal_apply]
  exact (h.reverse_grade ha).cutoff_row x.val N n

/-- Matched cutoffs converge in the graph norm. -/
theorem CorePair.graph_limit (h : CorePair A B) (ha : Homogeneous A s t)
    (x : (maximalAdjoint B).domain) :
    Tendsto (fun N => ((cutoff x.val (N + s) : Space ι),
      (A (cutoff x.val (N + s)) : Space ι))) atTop (𝓝 (x.val, maximalAdjoint B x)) := by
  simp only [h.cutoff_eq ha]
  exact ((cutoff_tendsto _).comp (tendsto_add_atTop_nat s)).prodMk_nhds
    ((cutoff_tendsto _).comp (tendsto_add_atTop_nat t))

/-- The maximal adjoint is the closure of the algebraic conjugate transpose. -/
theorem CorePair.closure_eq (h : CorePair A B) (ha : Homogeneous A s t) :
    (onCore A).closure = maximalAdjoint B := by
  apply LinearPMap.eq_of_eq_graph
  rw [← h.closable.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _
    (LinearPMap.le_graph_of_le h.le_maximal) (maximal_closed B)) ?_
  intro p hp
  obtain ⟨x, rfl⟩ := (maximalAdjoint B).mem_graph_iff'.mp hp
  change _ ∈ ((onCore A).graph.topologicalClosure : Set (Space ι × Space ι))
  rw [Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (h.graph_limit ha x)
    (Eventually.of_forall fun N => (onCore A).mem_graph (cutoff x.val (N + s)))

theorem CorePair.maximal_adjoint (h : CorePair A B) (ha : Homogeneous A s t) :
    (maximalAdjoint A).adjoint = maximalAdjoint B :=
  (maximal_adjoint_eq_closure h).trans (h.closure_eq ha)

end QM.Boson
end
