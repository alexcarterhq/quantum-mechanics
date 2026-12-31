module

public import QM.Boson.Gamma
import Mathlib.Tactic.Ring

/-!
# Normalized transition amplitudes in passive linear optics

Rows of A are output ports, columns are input ports. A repeated output
label repeats the corresponding row. A repeated input label repeats a
column. Both repetition factorials are needed when passing from ordered
creation products to unit occupation states.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A : Matrix κ ι ℂ} {k : ℕ}

/-- A list of k particles, retaining arbitrary repetitions. -/
def occupancy (c : Fin k → ι) : Occupation ι := counts (List.ofFn c)

@[simp] theorem grade_occupancy (c : Fin k → ι) : grade (occupancy c) = k := by
  rw [occupancy, grade_counts, List.length_ofFn]

theorem exists_occupancy (n : Occupation ι) (h : grade n = k) :
    ∃ c : Fin k → ι, occupancy c = n := by
  have he : (labels n).length = k := (labels_length n).trans h
  rw [← he]
  exact ⟨(labels n).get, by rw [occupancy, List.ofFn_get, counts_labels]⟩

theorem packet_ports (c : Fin k → ι) :
    (packet (port ∘ c) : Space ι) = normalizer (occupancy c) • ket (occupancy c) := by
  rw [packet, ← List.map_ofFn, prepare_ports, Submodule.coe_smul, coe_e]
  rfl

theorem gamma_packet (hA : Aᴴ * A = 1) (u : Fin k → ι → ℂ) :
    gamma hA (packet u : Space ι) = (packet (A.mulVec ∘ u) : Space κ) := by
  rw [packet, gamma_prepare, List.map_ofFn, packet]

/-- Unnormalized, ordered creation products give the bare permanent. -/
theorem packet_transition (hA : Aᴴ * A = 1) (r : Fin k → κ) (c : Fin k → ι) :
    ⟪(packet (port ∘ r) : Space κ), gamma hA (packet (port ∘ c) : Space ι)⟫_ℂ =
      (A.submatrix r c).permanent := by
  rw [gamma_packet]
  refine (packet_port_inner r (A.mulVec ∘ port ∘ c)).trans ?_
  congr 1
  ext i j
  simp [port]

/-- A transition between normalized occupation states. This formula
includes input and output collisions and the vacuum. -/
theorem permanent_amplitude (hA : Aᴴ * A = 1) (r : Fin k → κ) (c : Fin k → ι) :
    gamma hA (ket (occupancy c)) (occupancy r) = (A.submatrix r c).permanent /
      (normalizer (occupancy r) * normalizer (occupancy c)) := by
  have he := packet_transition hA r c
  rw [packet_ports, packet_ports, map_smul, inner_smul_left, inner_smul_right,
    conj_normalizer, inner_ket_left] at he
  rw [eq_div_iff (mul_ne_zero (normalizer_ne_zero _) (normalizer_ne_zero _)), ← he]
  ring

/-- The Born weight for a specified output occupation. -/
theorem permanent_probability (hA : Aᴴ * A = 1) (r : Fin k → κ) (c : Fin k → ι) :
    ‖gamma hA (ket (occupancy c)) (occupancy r)‖ ^ 2 = ‖(A.submatrix r c).permanent‖ ^ 2 /
      ((multiplicity (occupancy r) : ℝ) * multiplicity (occupancy c)) := by
  rw [permanent_amplitude, norm_div, div_pow, norm_mul, mul_pow, normalizer, normalizer,
    root_norm_sq, root_norm_sq]

omit [DecidableEq ι] in
/-- With no repeated port, both normalization factors are one. -/
theorem multiplicity_simple (n : Occupation ι) (h : ∀ i, n i ≤ 1) :
    multiplicity n = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have : n i = 0 ∨ n i = 1 := by have := h i; omega
  rcases this with hi | hi <;> simp [hi]

theorem permanent_simple (hA : Aᴴ * A = 1) (r : Fin k → κ) (c : Fin k → ι)
    (hr : ∀ i, occupancy r i ≤ 1) (hc : ∀ j, occupancy c j ≤ 1) :
    gamma hA (ket (occupancy c)) (occupancy r) = (A.submatrix r c).permanent := by
  rw [permanent_amplitude, normalizer, normalizer, multiplicity_simple _ hr,
    multiplicity_simple _ hc, root_one, one_mul, div_one]

end QM.Boson
end
