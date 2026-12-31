module

public import QM.Boson.Hamiltonian
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Parseval identity and the exact block domain

The occupation norm is the sum of squared norms of all symmetric
components. The maximal domain of dΓ(H) consists precisely of vectors
for which the transformed components are square summable.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem grade_partition (n : Occupation ι) :
    ∃! k : ℕ, n ∈ (↑(Finset.univ.piAntidiag k : Finset (Occupation ι)) : Set (Occupation ι)) := by
  refine ⟨grade n, Finset.mem_piAntidiag.mpr ⟨rfl, fun i _ => Finset.mem_univ i⟩,
    fun k hk => ?_⟩
  exact (Finset.mem_piAntidiag.mp hk).1.symm

theorem sum_by_grade {f : Occupation ι → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun k : ℕ => ∑ n ∈ Finset.univ.piAntidiag k, f n) a := by
  let s : ℕ → Set (Occupation ι) := fun k => ↑(Finset.univ.piAntidiag k : Finset (Occupation ι))
  refine ((Set.sigmaEquiv s grade_partition).hasSum_iff.mpr h).sigma (fun k => ?_)
  change HasSum (fun n : ↥(Finset.univ.piAntidiag k : Finset (Occupation ι)) => f n.val)
    (∑ n ∈ Finset.univ.piAntidiag k, f n)
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype _

theorem summable_by_grade {f : Occupation ι → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Summable f ↔ Summable (fun k : ℕ => ∑ n ∈ Finset.univ.piAntidiag k, f n) := by
  refine ⟨fun h => (sum_by_grade h.hasSum).summable, fun h => ?_⟩
  let s : ℕ → Set (Occupation ι) := fun k => ↑(Finset.univ.piAntidiag k : Finset (Occupation ι))
  apply (summable_partition (f := f) (s := s) hf grade_partition).mpr
  constructor
  · intro k
    exact (hasSum_fintype (fun n : ↥(Finset.univ.piAntidiag k : Finset (Occupation ι)) =>
      f n.val)).summable
  exact h.congr fun k => (Finset.tsum_subtype (Finset.univ.piAntidiag k) f).symm

theorem coordinates_born (x : Space ι) (k : ℕ) :
    ‖coordinates ι k x‖ ^ 2 = Projective.weight (numberEvent ι {(k : ℝ)}) x := by
  rw [← coordinates_event, coordinates_norm (sector_projection_mem _ _), Projective.weight]

theorem coordinates_parseval (x : Space ι) :
    HasSum (fun k : ℕ => ‖coordinates ι k x‖ ^ 2) (‖x‖ ^ 2) := by
  simp only [coordinates_born, number_probability]
  exact sum_by_grade (norm_sq_hasSum x)

theorem pack_norm {k : ℕ} {ψ : Ordered ι k} (hψ : ψ ∈ symmetricSector ι k) :
    ‖pack ψ‖ = ‖ψ‖ := by
  rw [← coordinates_norm (pack_mem ψ), coordinates_pack hψ]

theorem packed_block_norm {k : ℕ} {ψ : Ordered ι k} (hψ : ψ ∈ symmetricSector ι k) :
    ∑ n ∈ Finset.univ.piAntidiag k, ‖pack ψ n‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [← number_probability, Projective.weight, (sector_projection _).mp (pack_mem ψ),
    pack_norm hψ]

theorem row_block_norm (H : Matrix ι ι ℂ) (x : Space ι) (k : ℕ) :
    ∑ n ∈ Finset.univ.piAntidiag k, ‖row (dGammaCore Hᴴ) x n‖ ^ 2 =
      ‖tensorSum H k (coordinates ι k x)‖ ^ 2 := by
  have hs := tensorSum_symmetric H (⟨coordinates ι k x, coordinates_mem x⟩ : symmetricSector ι k)
  refine Eq.trans ?_ (packed_block_norm hs)
  refine Finset.sum_congr rfl fun n hn => ?_
  have he : grade n = k := (Finset.mem_piAntidiag.mp hn).1
  rw [row_from_sector, he]

/-- The criterion involves the true sector Hamiltonians, so that
cancellation within a block is respected. -/
theorem dGamma_domain_coordinates (H : Matrix ι ι ℂ) (x : Space ι) :
    x ∈ (dGamma H).domain ↔
      Summable (fun k : ℕ => ‖tensorSum H k (coordinates ι k x)‖ ^ 2) := by
  rw [dGamma, maximal_domain_iff, mem_two_iff, summable_by_grade (fun _ => sq_nonneg _)]
  simp only [row_block_norm]

theorem dGamma_norm_coordinates (H : Matrix ι ι ℂ) (x : (dGamma H).domain) :
    HasSum (fun k : ℕ => ‖tensorSum H k (coordinates ι k x.val)‖ ^ 2)
      (‖dGamma H x‖ ^ 2) := by
  simpa only [coordinates_dGamma] using coordinates_parseval (dGamma H x)

end QM.Boson
end
