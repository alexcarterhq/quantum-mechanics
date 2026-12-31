module

public import QM.BoseHubbard.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact operator domain at nonzero uniform interaction

For Uᵢ bounded away from zero with a common sign, the domain is D(N²).
The proof controls the high particle sectors by completing a square,
and also proves equality with the ordinary operator sum on its natural
intersection domain.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem fourth_bound (A : Matrix ι ι ℂ) {U : ι → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, u ≤ U i) (ψ : symmetricSector ι k) :
    u ^ 2 * ((k : ℝ) ^ 2 * ‖ψ.val‖) ≤
      (4 * u * Fintype.card ι) * ‖block A U k ψ.val‖ + correction A u ^ 2 * ‖ψ.val‖ := by
  have hb := mul_le_mul_of_nonneg_left (block_lower A hu h ψ) (show 0 ≤ 2 * u by positivity)
  have hs := mul_nonneg (sq_nonneg (u * k - correction A u)) (norm_nonneg ψ.val)
  linarith

private theorem summable_of_bound {a b c : ℝ} {v w z : ℕ → ℝ}
    (ha : 0 < a) (hv : ∀ k, 0 ≤ v k)
    (he : ∀ k, a * v k ≤ b * w k + c * z k)
    (hw : Summable (fun k => w k ^ 2)) (hz : Summable (fun k => z k ^ 2)) :
    Summable (fun k => v k ^ 2) := by
  have hm : Summable (fun k => (a * v k) ^ 2) := by
    refine (((hw.mul_left (b ^ 2)).add (hz.mul_left (c ^ 2))).mul_left 2).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun k => ?_)
    apply le_trans (pow_le_pow_left₀ (mul_nonneg ha.le (hv k)) (he k) 2)
    exact add_sq_le.trans_eq (by rw [mul_pow, mul_pow])
  refine (hm.mul_left (a ^ 2)⁻¹).congr fun k => ?_
  rw [mul_pow, inv_mul_cancel_left₀ (by positivity : a ^ 2 ≠ 0)]

/-- Repulsive interactions on every site control the full fourth number moment. -/
theorem repulsive_domain (A : Matrix ι ι ℂ) {U : ι → ℝ} {u : ℝ}
    (hu : 0 < u) (h : ∀ i, u ≤ U i) :
    (hamiltonian A U).domain = (numberSquared ι).domain := by
  refine le_antisymm ?_ (numberSquared_le A U)
  intro x hx
  rw [numberSquared_blocks]
  exact summable_of_bound (a := u ^ 2) (b := 4 * u * Fintype.card ι)
    (c := correction A u ^ 2) (w := fun k => ‖block A U k (coordinates ι k x)‖)
    (z := fun k => ‖coordinates ι k x‖)
    (by positivity) (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (fun k => fourth_bound A hu.le h ⟨coordinates ι k x, coordinates_mem x⟩)
    ((domain_blocks A U x).mp hx) (coordinates_parseval x).summable

theorem block_neg (A : Matrix ι ι ℂ) (U : ι → ℝ) (ψ : Ordered ι k) :
    block (-A) (-U) k ψ = -(block A U k ψ) := by
  ext p
  change block (-A) (-U) k ψ p = -(block A U k ψ p)
  rw [block_apply, block_apply]
  simp only [interaction, Matrix.neg_apply, Pi.neg_apply, neg_div, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, neg_add]

theorem attractive_domain (A : Matrix ι ι ℂ) {U : ι → ℝ} {u : ℝ}
    (hu : u < 0) (h : ∀ i, U i ≤ u) :
    (hamiltonian A U).domain = (numberSquared ι).domain := by
  have hd := repulsive_domain (-A) (U := -U) (neg_pos.mpr hu)
    (fun i => neg_le_neg (h i))
  ext x
  rw [← hd, domain_blocks, domain_blocks]
  simp only [block_neg, norm_neg]

theorem uniform_domain (A : Matrix ι ι ℂ) {u : ℝ} (hu : u ≠ 0) :
    (hamiltonian A (fun _ => u)).domain = (numberSquared ι).domain := by
  rcases lt_or_gt_of_ne hu with h | h
  · exact attractive_domain A h (fun _ => le_rfl)
  exact repulsive_domain A h (fun _ => le_rfl)

theorem sum_restriction (A : Matrix ι ι ℂ) (U : ι → ℝ) :
    dGamma A + diagonal (interaction U) ≤ hamiltonian A U := by
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨x, rfl⟩ := (dGamma A + diagonal (interaction U)).mem_graph_iff'.mp hp
  exact sum_graph A U x.val x.property.1 x.property.2

theorem equals_sum_of_domain (A : Matrix ι ι ℂ) (U : ι → ℝ)
    (hd : (hamiltonian A U).domain = (numberSquared ι).domain) :
    hamiltonian A U = dGamma A + diagonal (interaction U) := by
  have hs := sum_restriction A U
  apply LinearPMap.ext
  · refine le_antisymm ?_ hs.1
    rw [hd, LinearPMap.add_domain]
    exact le_inf (numberSquared_le_number.trans (number_domain_le_dGamma A))
      (numberSquared_le_potential U)
  intro x hx hy
  exact (LinearPMap.apply_comp_inclusion hs ⟨x, hy⟩).symm

theorem uniform_sum (A : Matrix ι ι ℂ) {u : ℝ} (hu : u ≠ 0) :
    hamiltonian A (fun _ => u) = dGamma A + diagonal (interaction (fun _ => u)) :=
  equals_sum_of_domain A _ (uniform_domain A hu)

end QM.BoseHubbard
end
