module

public import QM.Coherent.State
public import QM.Boson.Cutoff

/-!
# Product states and unbounded product distributions

For a finite set of modes, rectangular cutoffs are cofinal among finite
sets of configurations. This turns the finite product-of-sums identity
into a normalization theorem for nonnegative weights and a factorization
of inner products of Hilbert vectors.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def box (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (Occupation ι) :=
  Fintype.piFinset (fun _ => Finset.range N)

theorem box_exhaust : Tendsto (box ι) atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_gt_atTop (s.sup grade)] with N hN
  intro n hn
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
  exact ((le_grade n i).trans (Finset.le_sup (f := grade) hn)).trans_lt hN

theorem box_limit {R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    {p : ι → ℕ → R} {a : ι → R} (h : ∀ i, HasSum (p i) (a i)) :
    Tendsto (fun N => ∑ n ∈ box ι N, ∏ i, p i (n i)) atTop (𝓝 (∏ i, a i)) := by
  simp only [box, Finset.sum_prod_piFinset]
  exact tendsto_finsetProd (f := fun i N => ∑ k ∈ Finset.range N, p i k)
    Finset.univ (fun i _ => (h i).tendsto_sum_nat)

/-- Product of unnormalized, nonnegative mode weights. -/
theorem product_hasSum {p : ι → ℕ → ℝ} {a : ι → ℝ}
    (hn : ∀ i k, 0 ≤ p i k) (h : ∀ i, HasSum (p i) (a i)) :
    HasSum (fun n : Occupation ι => ∏ i, p i (n i)) (∏ i, a i) := by
  have hm : Monotone (fun s : Finset (Occupation ι) => ∑ n ∈ s, ∏ i, p i (n i)) :=
    fun _ _ hs => Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Finset.prod_nonneg fun i _ => hn i _)
  exact (tendsto_iff_tendsto_subseq_of_monotone hm box_exhaust).mpr (box_limit h)

/-- Normalization of an independent joint count distribution. -/
theorem product_normalized {p : ι → ℕ → ℝ}
    (hn : ∀ i k, 0 ≤ p i k) (h : ∀ i, HasSum (p i) 1) :
    HasSum (fun n : Occupation ι => ∏ i, p i (n i)) 1 := by
  simpa using product_hasSum (a := fun _ => 1) hn h

/-- A nonnegative function of any mode has its one-mode expectation
under the full product law. -/
theorem product_moment {p : ι → ℕ → ℝ} (hn : ∀ i k, 0 ≤ p i k)
    (hp : ∀ i, HasSum (p i) 1) (i : ι) {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : HasSum (fun k => f k * p i k) a) :
    HasSum (fun n : Occupation ι => f (n i) * ∏ j, p j (n j)) a := by
  let q := fun j k => if j = i then f k * p j k else p j k
  let b := fun j => if j = i then a else 1
  have hq (j : ι) : HasSum (q j) (b j) := by
    by_cases hj : j = i
    · subst j
      simpa [q, b] using hs
    simpa [q, b, hj] using hp j
  have hqn (j k) : 0 ≤ q j k := by
    unfold q
    split
    · exact mul_nonneg (hf k) (hn j k)
    exact hn j k
  have hb : (∏ j, b j) = a := by simp [b]
  have h := product_hasSum hqn hq
  rw [hb] at h
  refine h.congr_fun (fun n => ?_)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (n j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => p j (n j)) (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, q j (n j) =
      ∏ j ∈ Finset.univ.erase i, p j (n j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp only [q, ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [he, show q i (n i) = f (n i) * p i (n i) by simp [q], mul_assoc]

/-- A product of square-summable mode amplitudes is a Fock vector. -/
theorem product_mem (u : ι → ℓ²(ℕ, ℂ)) :
    Memℓp (fun n : Occupation ι => ∏ i, u i (n i)) 2 := by
  rw [mem_two_iff]
  simp only [norm_prod, ← Finset.prod_pow]
  exact (product_hasSum (p := fun i k => ‖u i k‖ ^ 2) (a := fun i => ‖u i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun i => Coherent.norm_sq_hasSum (u i))).summable

def productState (u : ι → ℓ²(ℕ, ℂ)) : Space ι := ⟨_, product_mem u⟩

theorem productState_apply (u : ι → ℓ²(ℕ, ℂ)) (n : Occupation ι) :
    productState u n = ∏ i, u i (n i) := rfl

theorem productState_inner (u v : ι → ℓ²(ℕ, ℂ)) :
    ⟪productState u, productState v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  have h := box_limit (p := fun i k => ⟪u i k, v i k⟫_ℂ) (a := fun i => ⟪u i, v i⟫_ℂ)
    (fun i => lp.hasSum_inner (u i) (v i))
  have ht := (lp.hasSum_inner (𝕜 := ℂ) (productState u) (productState v)).comp box_exhaust
  refine tendsto_nhds_unique ht (h.congr fun N => ?_)
  apply Finset.sum_congr rfl
  intro n _
  simp only [productState_apply, RCLike.inner_apply, Finset.prod_mul_distrib, map_prod]

end QM.Boson
end
