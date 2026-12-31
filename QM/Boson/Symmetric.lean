module

public import QM.Boson.Transition
public import QM.Identical
import Mathlib.Tactic.Ring

/-!
# Symmetrized products in first quantization

Use ordered k-tuples of complete one-particle labels as coordinates.
The symmetrized product with factor 1/√(k!) has the same overlap as
the corresponding, generally unnormalized, creation product.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix
open Equiv

abbrev Ordered (ι : Type*) (k : ℕ) := EuclideanSpace ℂ (Fin k → ι)

variable {ι : Type*} {k : ℕ}

/-- The sum over all permutations, with repetitions retained. -/
def symmetrize (u : Fin k → ι → ℂ) (p : Fin k → ι) : ℂ :=
  (Identical.orbitalMatrix u p).permanent

theorem symmetrize_sum (u : Fin k → ι → ℂ) (p : Fin k → ι) :
    symmetrize u p = ∑ σ : Perm (Fin k), Identical.product u σ p := rfl

/-- The 1/√(k!) convention matching the Fock creation product. -/
def wave (u : Fin k → ι → ℂ) : Ordered ι k :=
  WithLp.toLp 2 (fun p => Identical.normalizer (Fin k) * symmetrize u p)

theorem wave_apply (u : Fin k → ι → ℂ) (p : Fin k → ι) :
    wave u p = Identical.normalizer (Fin k) * symmetrize u p := rfl

theorem wave_bosonic (u : Fin k → ι → ℂ) : Identical.Bosonic (wave u).ofLp := by
  intro p σ
  have he : Identical.orbitalMatrix u (p ∘ σ) =
      (Identical.orbitalMatrix u p).submatrix id σ := rfl
  rw [wave_apply, wave_apply, symmetrize, symmetrize, he, Matrix.permanent_permute_rows]

variable [Fintype ι]

theorem product_symmetrized (u v : Fin k → ι → ℂ) (σ : Perm (Fin k)) :
    ∑ p : Fin k → ι, conj (Identical.product u σ p) * symmetrize v p =
      (overlaps u v).permanent := by
  calc
    _ = ∑ τ : Perm (Fin k), ∑ p : Fin k → ι,
        conj (Identical.product u σ p) * Identical.product v τ p := by
      simp only [symmetrize_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ((overlaps u v).transpose.submatrix id σ).permanent := by
      simp_rw [Identical.product_overlap]
      rfl
    _ = _ := by rw [Matrix.permanent_permute_rows, Matrix.permanent_transpose]

theorem symmetrized_pairing (u v : Fin k → ι → ℂ) :
    ∑ p : Fin k → ι, conj (symmetrize u p) * symmetrize v p =
      (Fintype.card (Perm (Fin k)) : ℂ) * (overlaps u v).permanent := by
  calc
    _ = ∑ σ : Perm (Fin k), ∑ p : Fin k → ι,
        conj (Identical.product u σ p) * symmetrize v p := by
      simp only [symmetrize_sum u, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by simp [product_symmetrized]

theorem wave_inner (u v : Fin k → ι → ℂ) :
    ⟪wave u, wave v⟫_ℂ = (overlaps u v).permanent := by
  calc
    _ = (conj (Identical.normalizer (Fin k)) * Identical.normalizer (Fin k)) *
        ∑ p : Fin k → ι, conj (symmetrize u p) * symmetrize v p := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [RCLike.inner_apply, wave_apply, wave_apply, map_mul]
      ring
    _ = _ := by rw [symmetrized_pairing, ← mul_assoc, Identical.normalizer_norm, one_mul]

variable [DecidableEq ι]

theorem packet_first_quantized (u v : Fin k → ι → ℂ) :
    ⟪(packet u : Space ι), (packet v : Space ι)⟫_ℂ = ⟪wave u, wave v⟫_ℂ :=
  (packet_inner u v).trans (wave_inner u v).symm

/-- Conversion of one ordered-coordinate amplitude from an occupation amplitude. -/
theorem wave_packet (u : Fin k → ι → ℂ) (p : Fin k → ι) :
    wave u p = (Identical.normalizer (Fin k) * normalizer (occupancy p)) *
      (packet u : Space ι) (occupancy p) := by
  have he : ⟪(packet (port ∘ p) : Space ι), (packet u : Space ι)⟫_ℂ =
      (Identical.orbitalMatrix u p).transpose.permanent := packet_port_inner p u
  rw [packet_ports, inner_smul_left, conj_normalizer, inner_ket_left,
    Matrix.permanent_transpose] at he
  rw [wave_apply, symmetrize, ← he, mul_assoc]

end QM.Boson
end
