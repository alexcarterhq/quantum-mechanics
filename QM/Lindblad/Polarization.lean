module

public import QM.Lindblad.Continuity.Pair
public import QM.Lindblad.Tomography
import Mathlib.Tactic.Module

/-!
# A specified set of d² pure-state probes

Use the basis kets and the equally weighted superpositions with phases
1 and i for each unordered pair of basis kets.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Polarization

variable {d : Type*} [Fintype d] [LinearOrder d]

def prepare (p : d × d) : Ket d :=
  if h : p.1 < p.2 then pair h.ne 1
  else if k : p.2 < p.1 then pair k.ne Complex.I
  else Ket.basis p.1

theorem prepare_diagonal (i : d) : prepare (i,i) = Ket.basis i := by
  simp [prepare]

theorem prepare_real {i j : d} (h : i < j) :
    prepare (i,j) = pair h.ne 1 := by simp [prepare, h]

theorem prepare_imag {i j : d} (h : i < j) :
    prepare (j,i) = pair h.ne Complex.I := by simp [prepare, h.not_gt, h]

def space (d : Type*) [Fintype d] [LinearOrder d] : Submodule ℂ (Mat d) :=
  Submodule.span ℂ (Set.range fun p : d × d => (MState.pure (prepare p)).m)

theorem prepare_mem (p : d × d) : (MState.pure (prepare p)).m ∈ space d :=
  Submodule.subset_span ⟨p,rfl⟩

theorem diagonal_mem (i : d) : unit i i ∈ space d := by
  have hm := prepare_mem (i,i)
  rwa [prepare_diagonal, basis_mat] at hm

theorem pair_mem {i j : d} (h : i < j) : unit i j ∈ space d ∧ unit j i ∈ space d := by
  have hr := prepare_mem (i,j)
  have hi := prepare_mem (j,i)
  rw [prepare_real h] at hr
  rw [prepare_imag h] at hi
  have hm : unit i j + unit j i ∈ space d := by
    rw [← real_part h.ne]
    exact (space d).sub_mem ((space d).sub_mem ((space d).smul_mem _ hr)
      (diagonal_mem i)) (diagonal_mem j)
  have hn : unit i j - unit j i ∈ space d := by
    rw [← imag_part h.ne]
    exact (space d).smul_mem _ ((space d).sub_mem ((space d).sub_mem
      ((space d).smul_mem _ hi) (diagonal_mem i)) (diagonal_mem j))
  constructor
  · have he : unit i j = (2 : ℂ)⁻¹ • ((unit i j + unit j i) + (unit i j - unit j i)) := by
      module
    rw [he]
    exact (space d).smul_mem _ ((space d).add_mem hm hn)
  have he : unit j i = (2 : ℂ)⁻¹ • ((unit i j + unit j i) - (unit i j - unit j i)) := by
    module
  rw [he]
  exact (space d).smul_mem _ ((space d).sub_mem hm hn)

theorem unit_mem (i j : d) : unit i j ∈ space d := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (pair_mem h).1
  · exact diagonal_mem _
  · exact (pair_mem h).2

theorem spans (d : Type*) [Fintype d] [LinearOrder d] : space d = ⊤ := by
  apply top_unique
  intro X htop
  clear htop
  induction X using Matrix.induction_on' with
  | h_zero => exact (space d).zero_mem
  | h_add X Y hX hY => exact (space d).add_mem hX hY
  | h_std_basis i j z =>
    have he := (space d).smul_mem z (unit_mem i j)
    rwa [unit, Matrix.smul_single, smul_eq_mul, mul_one] at he

def index (d : Type*) [Fintype d] : Probes.Label d ≃ d × d :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, sq])).symm

def probes (d : Type*) [Fintype d] [LinearOrder d] : Probes d :=
  let v := fun n => prepare (index d n)
  have hs : Submodule.span ℂ (Set.range fun n => (MState.pure (v n)).m) = ⊤ := by
    change Submodule.span ℂ
      (Set.range ((fun p => (MState.pure (prepare p)).m) ∘ index d)) = ⊤
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact spans d
  ⟨v, linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge
    (by simp [Module.finrank_matrix, sq]), hs⟩

theorem probes_ket (p : d × d) : (probes d).ket ((index d).symm p) = prepare p := by
  change prepare (index d ((index d).symm p)) = _
  rw [Equiv.apply_symm_apply]

end Polarization

end QM.Lindblad
end
