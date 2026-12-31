module

public import QM.BoseHubbard.Atomic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ground states of independent Bose–Hubbard sites

The eigenvalue equation here includes the domain of the full operator.
Equality in the variational principle is characterized even when the
lowest energy is degenerate.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Atomic

variable {ι : Type*} [Fintype ι] {u μ E : ℝ} {n : ℕ}

/-- A subspace of the physical Hilbert space, with domain membership
encoded by the graph of the grand Hamiltonian. -/
def eigenspace (ι : Type*) [Fintype ι] (u μ E : ℝ) : Submodule ℂ (Space ι) :=
  (grand ι u μ).graph.comap
    ((LinearMap.id : Space ι →ₗ[ℂ] Space ι).prod ((E : ℂ) • LinearMap.id))

theorem mem_eigenspace {x : Space ι} :
    x ∈ eigenspace ι u μ E ↔ (x, (E : ℂ) • x) ∈ (grand ι u μ).graph := Iff.rfl

theorem eigenspace_iff {x : Space ι} :
    x ∈ eigenspace ι u μ E ↔ ∀ m, x m ≠ 0 → level u μ m = E := by
  rw [mem_eigenspace, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, he⟩ m hm
    have h := diagonal_apply (level u μ) y m
    change grand ι u μ y m = _ at h
    rw [he] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ hm h.symm)
  intro hs
  have hd : x ∈ (grand ι u μ).domain := by
    rw [grand, diagonal_domain]
    refine ((norm_sq_hasSum x).summable.mul_left (E ^ 2)).congr ?_
    intro m
    by_cases hm : x m = 0
    · simp [hm]
    rw [hs m hm]
  refine ⟨⟨_, hd⟩, rfl, ?_⟩
  apply lp.ext
  funext m
  change diagonal (level u μ) ⟨x, hd⟩ m = (E : ℂ) * x m
  rw [diagonal_apply]
  by_cases hm : x m = 0
  · simp [hm]
  rw [hs m hm]

theorem ket_eigen {m : Occupation ι} :
    ket m ∈ eigenspace ι u μ E ↔ level u μ m = E := by
  rw [eigenspace_iff]
  refine ⟨fun h => h m (by simp), ?_⟩
  intro h k hk
  by_cases he : m = k
  · exact he ▸ h
  simp [he] at hk

theorem mean (x : (grand ι u μ).domain) :
    HasSum (fun m => level u μ m * ‖x.val m‖ ^ 2) (⟪x.val, grand ι u μ x⟫_ℂ).re := by
  simpa only [Complex.ofReal_re] using! Complex.hasSum_re (diagonal_mean (level u μ) x)

/-- Equality in the variational principle is exactly support in the bottom eigenspace. -/
theorem minimum_iff (hu : 0 ≤ u) (hc : Cell u μ n) (x : (grand ι u μ).domain) :
    (⟪x.val, grand ι u μ x⟫_ℂ).re = base ι u μ n * ‖x.val‖ ^ 2 ↔
      x.val ∈ eigenspace ι u μ (base ι u μ n) := by
  rw [eigenspace_iff]
  have hn := (norm_sq_hasSum x.val).mul_left (base ι u μ n)
  have hl (m : Occupation ι) : base ι u μ n * ‖x.val m‖ ^ 2 ≤ level u μ m * ‖x.val m‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (level_lower hu hc m) (sq_nonneg _)
  constructor
  · intro he m hm
    by_contra h
    have hp := mul_lt_mul_of_pos_right ((level_lower hu hc m).lt_of_ne (Ne.symm h))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm))
    exact (hasSum_lt (i := m) hl hp hn (mean x)).ne he.symm
  intro hs
  refine (mean x).unique (hn.congr_fun ?_)
  intro m
  by_cases hm : x.val m = 0
  · simp [hm]
  rw [hs m hm]

/-- Uniform control of the weight outside the filled configuration by
the excess energy. This holds for arbitrary domain vectors. -/
theorem gap_bound (hu : 0 ≤ u) (hc : Cell u μ n) (x : (grand ι u μ).domain) :
    base ι u μ n * ‖x.val‖ ^ 2 +
      excitation u μ n * (‖x.val‖ ^ 2 - ‖x.val (filled ι n)‖ ^ 2) ≤
      (⟪x.val, grand ι u μ x⟫_ℂ).re := by
  have hn := norm_sq_hasSum x.val
  have hs := hasSum_ite_eq (filled ι n) (‖x.val (filled ι n)‖ ^ 2)
  refine hasSum_le ?_ ((hn.mul_left _).add ((hn.sub hs).mul_left _)) (mean x)
  intro m
  by_cases hm : m = filled ι n
  · simp [hm, base]
  rw [ite_eq_right hm, sub_zero, ← add_mul]
  exact mul_le_mul_of_nonneg_right (level_gap hu hc hm) (sq_nonneg _)

theorem simple_iff (hu : 0 ≤ u) (hi : Interior u μ n) {x : Space ι} :
    x ∈ eigenspace ι u μ (base ι u μ n) ↔
      x = x (filled ι n) • ket (filled ι n) := by
  constructor
  · rw [eigenspace_iff]
    intro hs
    apply lp.ext
    funext m
    by_cases hm : m = filled ι n
    · simp [hm]
    have hz : x m = 0 := by_contra fun hn => hm ((level_simple hu hi m).mp (hs m hn))
    simp [hz, Ne.symm hm]
  intro he
  rw [he]
  exact Submodule.smul_mem _ _ (ket_eigen.mpr rfl)

/-- A normalized minimizer is precisely the uniformly filled ket
up to a phase. -/
theorem unique_ground (hu : 0 ≤ u) (hi : Interior u μ n)
    (x : (grand ι u μ).domain) (hx : ‖x.val‖ = 1) :
    (⟪x.val, grand ι u μ x⟫_ℂ).re = base ι u μ n ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ x.val = z • ket (filled ι n) := by
  have he := minimum_iff hu hi.cell x
  rw [hx, one_pow, mul_one] at he
  rw [he]
  constructor
  · intro hm
    have hz := (simple_iff hu hi).mp hm
    refine ⟨_, ?_, hz⟩
    rw [hz, norm_smul, norm_ket, mul_one] at hx
    exact hx
  rintro ⟨z, _, hz⟩
  rw [hz]
  exact Submodule.smul_mem _ _ (ket_eigen.mpr rfl)

end Atomic

end QM.BoseHubbard
end
