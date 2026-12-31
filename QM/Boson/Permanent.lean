module

public import QM.Boson.Labels
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin

/-!
# Permanents of orbital overlaps

Removing one boson from a creation product sums over all possible
locations. Moving each creator across the pairing expands the permanent
of the matrix of orbital overlaps. All signs are positive.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

/-- Expansion down column zero, retaining the remaining rows in their original order. -/
theorem permanent_column {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    M.permanent = ∑ i, M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  cases k with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ k =>
    rw [Matrix.permanent, ← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succ]
    rfl

theorem permanent_row {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    M.permanent = ∑ i, M 0 i * (M.submatrix Fin.succ i.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_column]
  simp only [Matrix.transpose_apply, ← Matrix.transpose_submatrix, Matrix.permanent_transpose]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def packet {k : ℕ} (v : Fin k → ι → ℂ) : core ι := prepare (List.ofFn v)

@[simp] theorem packet_zero (v : Fin 0 → ι → ℂ) : packet v = e 0 := rfl

theorem packet_succ {k : ℕ} (v : Fin (k + 1) → ι → ℂ) :
    packet v = creator (v 0) (packet (v ∘ Fin.succ)) := by
  rw [packet, List.ofFn_succ, prepare]
  rfl

theorem annihilator_vacuum (u : ι → ℂ) : annihilator u (e 0) = 0 := by
  simp [annihilator_apply]

/-- Every occurrence of an orbital contributes a separate term. -/
theorem annihilator_packet {k : ℕ} (u : ι → ℂ) (v : Fin (k + 1) → ι → ℂ) :
    annihilator u (packet v) =
      ∑ j, (∑ i, conj (u i) * v j i) • packet (v ∘ j.succAbove) := by
  induction k with
  | zero =>
    rw [packet_succ, eq_add_of_sub_eq (orbital_ccr u (v 0) _)]
    simp [annihilator_vacuum]
  | succ k ih =>
    rw [packet_succ, eq_add_of_sub_eq (orbital_ccr u (v 0) _), Fin.sum_univ_succ,
      Fin.succAbove_zero, ih, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, packet_succ (v ∘ j.succ.succAbove)]
    simp only [Function.comp_def, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

/-- Rows correspond to bra orbitals and columns to ket orbitals. -/
def overlaps {k : ℕ} (u v : Fin k → ι → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of (fun i j => ∑ m, conj (u i m) * v j m)

theorem packet_inner {k : ℕ} (u v : Fin k → ι → ℂ) :
    ⟪packet u, packet v⟫_ℂ = (overlaps u v).permanent := by
  induction k with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ k ih =>
    rw [packet_succ, orbital_pair (u 0), annihilator_packet, inner_sum, permanent_row]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (inner_smul_right (packet (u ∘ Fin.succ)) (packet (v ∘ j.succAbove))
      (∑ i, conj (u 0 i) * v j i)).trans ?_
    rw [ih]
    rfl

/-- One mode product against an arbitrary orbital product. -/
theorem packet_port_inner {k : ℕ} (r : Fin k → ι) (v : Fin k → ι → ℂ) :
    ⟪packet (port ∘ r), packet v⟫_ℂ = (Matrix.of (fun i j => v j (r i))).permanent := by
  rw [packet_inner]
  congr 1
  ext i j
  simp [overlaps, port, Pi.single_apply]

end QM.Boson
end
