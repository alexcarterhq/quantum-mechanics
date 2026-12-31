module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Identical particles on a finite one-particle basis

A configuration lists one complete one-particle label per particle. The label
may include spin. Exchange symmetry is a postulate of the model. Vanishing
at repeated labels, orthogonality of exchange sectors and Slater determinant
normalization are consequences. No spin–statistics theorem is assumed.
-/

@[expose] public section
noncomputable section
namespace QM.Identical
open Equiv Finset
open scoped ComplexConjugate

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

def parity (σ : Perm ι) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

theorem parity_cases (σ : Perm ι) : parity σ = 1 ∨ parity σ = -1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [parity, h]

theorem parity_square (σ : Perm ι) : parity σ * parity σ = 1 := by
  rcases parity_cases σ with h | h <;> simp [h]

theorem parity_real (σ : Perm ι) : conj (parity σ) = parity σ := by simp [parity]

theorem parity_swap {i j : ι} (hij : i ≠ j) : parity (swap i j) = -1 := by
  simp [parity, Perm.sign_swap hij]

/-- A symmetric wavefunction in the position or occupation-label representation. -/
def Bosonic (ψ : (ι → X) → ℂ) : Prop := ∀ p (σ : Perm ι), ψ (p ∘ σ) = ψ p

/-- An antisymmetric wavefunction. -/
def Fermionic (ψ : (ι → X) → ℂ) : Prop :=
  ∀ p (σ : Perm ι), ψ (p ∘ σ) = parity σ * ψ p

theorem Fermionic.probability_invariant {ψ : (ι → X) → ℂ} (h : Fermionic ψ)
    (p : ι → X) (σ : Perm ι) : ‖ψ (p ∘ σ)‖ ^ 2 = ‖ψ p‖ ^ 2 := by
  rw [h]
  rcases parity_cases σ with e | e <;> simp [e]

/-- Two identical fermions cannot occupy the same one-particle label. -/
theorem exclusion {ψ : (ι → X) → ℂ} (h : Fermionic ψ) (p : ι → X) {i j : ι}
    (hij : i ≠ j) (heq : p i = p j) : ψ p = 0 := by
  have hp : p ∘ swap i j = p := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [heq]
    by_cases hj : k = j
    · subst k
      simp [heq]
    simp [swap_apply_of_ne_of_ne hi hj]
  have hv := h p (swap i j)
  rw [hp, parity_swap hij, neg_one_mul] at hv
  exact CharZero.eq_neg_self_iff.mp hv

omit [DecidableEq ι] in
/-- A product of copies of one orbital is symmetric without any averaging. -/
theorem condensate (f : X → ℂ) : Bosonic (ι := ι) (fun p => ∏ i, f (p i)) := by
  intro p σ
  exact Equiv.prod_comp σ (fun i => f (p i))

/-- Configurations as columns, orbitals as rows. -/
def orbitalMatrix (u : ι → X → ℂ) (p : ι → X) : Matrix ι ι ℂ :=
  Matrix.of fun i j => u i (p j)

def alternating (u : ι → X → ℂ) (p : ι → X) : ℂ := (orbitalMatrix u p).det

def normalizer (ι : Type*) [Fintype ι] [DecidableEq ι] : ℂ :=
  (Real.sqrt (Fintype.card (Perm ι)) : ℂ)⁻¹

/-- The prefactor is 1/√(N!) where N is the number of particles. -/
theorem normalizer_factorial :
    normalizer ι = (Real.sqrt (Nat.factorial (Fintype.card ι)) : ℂ)⁻¹ := by
  rw [normalizer, Fintype.card_perm]

def slater (u : ι → X → ℂ) (p : ι → X) : ℂ := normalizer ι * alternating u p

theorem slater_fermionic (u : ι → X → ℂ) : Fermionic (slater u) := by
  intro p σ
  have hp : orbitalMatrix u (p ∘ σ) = (orbitalMatrix u p).submatrix id σ := rfl
  simp only [slater, alternating, hp, Matrix.det_permute', parity]
  ring

theorem repeated_orbitals (u : ι → X → ℂ) {i j : ι} (hij : i ≠ j) (h : u i = u j) :
    slater u = 0 := by
  funext p
  have hr : orbitalMatrix u p i = orbitalMatrix u p j := by
    funext k
    simp [orbitalMatrix, h]
  rw [slater, alternating, Matrix.det_zero_of_row_eq hij hr, mul_zero]
  rfl

variable [Fintype X]

/-- The bosonic and fermionic sectors are orthogonal for at least two particles. -/
theorem sectors_orthogonal [Nontrivial ι] {ψ φ : (ι → X) → ℂ}
    (hs : Bosonic ψ) (ha : Fermionic φ) : ∑ p, conj (ψ p) * φ p = 0 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let e : (ι → X) ≃ (ι → X) :=
    ⟨fun p => p ∘ swap i j, fun p => p ∘ swap i j,
      fun p => by funext k; simp, fun p => by funext k; simp⟩
  apply CharZero.eq_neg_self_iff.mp
  calc
    _ = ∑ p, conj (ψ (p ∘ swap i j)) * φ (p ∘ swap i j) :=
      (e.sum_comp (fun p => conj (ψ p) * φ p)).symm
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hs p _, ha p _, parity_swap hij, neg_one_mul, mul_neg]

/-- Overlap matrix of two lists of one-particle orbitals. -/
def overlap (u v : ι → X → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ z, conj (u i z) * v j z

/-- A simple tensor with its orbitals permuted. -/
def product (u : ι → X → ℂ) (σ : Perm ι) (p : ι → X) : ℂ := ∏ i, u (σ i) (p i)

omit [Fintype X] in
theorem alternating_sum (u : ι → X → ℂ) (p : ι → X) :
    alternating u p = ∑ σ : Perm ι, parity σ * product u σ p := by
  rw [alternating, Matrix.det_apply']
  rfl

theorem product_overlap (u v : ι → X → ℂ) (σ τ : Perm ι) :
    ∑ p : ι → X, conj (product u σ p) * product v τ p =
      ∏ i, overlap u v (σ i) (τ i) := by
  simp only [product, map_prod, ← Finset.prod_mul_distrib, overlap, Matrix.of_apply,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem product_alternating (u v : ι → X → ℂ) (σ : Perm ι) :
    ∑ p : ι → X, conj (product u σ p) * alternating v p =
      parity σ * (overlap u v).det := by
  calc
    _ = ∑ τ : Perm ι, parity τ *
        ∑ p : ι → X, conj (product u σ p) * product v τ p := by
      simp only [alternating_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ((overlap u v).transpose.submatrix id σ).det := by
      simp_rw [product_overlap]
      rw [Matrix.det_apply']
      rfl
    _ = _ := by rw [Matrix.det_permute', Matrix.det_transpose]; rfl

theorem alternating_overlap (u v : ι → X → ℂ) :
    ∑ p : ι → X, conj (alternating u p) * alternating v p =
      (Fintype.card (Perm ι) : ℂ) * (overlap u v).det := by
  calc
    _ = ∑ σ : Perm ι, conj (parity σ) *
        ∑ p : ι → X, conj (product u σ p) * alternating v p := by
      simp only [alternating_sum u, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ _ : Perm ι, (overlap u v).det := by
      exact Finset.sum_congr rfl fun σ _ => by
        rw [product_alternating, parity_real, ← mul_assoc, parity_square, one_mul]
    _ = _ := by simp

theorem normalizer_norm :
    conj (normalizer ι) * normalizer ι * (Fintype.card (Perm ι) : ℂ) = 1 := by
  have hp : 0 < (Fintype.card (Perm ι) : ℝ) := by positivity
  have hn : (Fintype.card (Perm ι) : ℂ) ≠ 0 := by positivity
  have hs : (Real.sqrt (Fintype.card (Perm ι)) : ℂ) ^ 2 = (Fintype.card (Perm ι) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  rw [normalizer, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, hs, inv_mul_cancel₀ hn]

/-- Overlaps of many-fermion Slater states are determinants of one-body overlaps,
including when the individual lists are not orthonormal. -/
theorem slater_overlap (u v : ι → X → ℂ) :
    ∑ p : ι → X, conj (slater u p) * slater v p = (overlap u v).det := by
  calc
    _ = (conj (normalizer ι) * normalizer ι) *
        ∑ p : ι → X, conj (alternating u p) * alternating v p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [slater, slater, map_mul]; ring
    _ = _ := by rw [alternating_overlap, ← mul_assoc, normalizer_norm, one_mul]

theorem slater_normalized (u : ι → X → ℂ) (hu : overlap u u = 1) :
    ∑ p : ι → X, ‖slater u p‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  have he := slater_overlap u u
  rw [hu, Matrix.det_one] at he
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simpa only [Complex.conj_mul', Complex.ofReal_pow] using he

/-- A normalized vector in the Hilbert space of all configurations. -/
def fermionState (u : ι → X → ℂ) : EuclideanSpace ℂ (ι → X) := WithLp.toLp 2 (slater u)

theorem fermionState_unit (u : ι → X → ℂ) (hu : overlap u u = 1) :
    ‖fermionState u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  exact slater_normalized u hu

end QM.Identical
