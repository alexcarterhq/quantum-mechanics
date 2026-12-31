module

public import QM.Hubbard.DimerGate
public import QM.Hubbard.DimerGround
import Mathlib.Tactic.Module

/-!
# Effective exchange operator for one electron per site

On the encoded spins this is J/2 times SWAP minus J/2 times identity.
On the rest of the fermionic Fock space we choose the zero extension.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open InnerProductSpace (rankOne rankOne_apply isStarProjection_rankOne_self norm_rankOne)

def splitProjection : Observable Site := rankOne ℂ singlet singlet

theorem splitProjection_projection : IsStarProjection splitProjection :=
  isStarProjection_rankOne_self norm_singlet

theorem splitProjection_apply (v : Vec) :
    splitProjection v = ⟪singlet,v⟫_ℂ • singlet := rankOne_apply ..

theorem splitProjection_norm : ‖splitProjection‖ = 1 := by
  rw [splitProjection, norm_rankOne, norm_singlet, one_mul]

def effective (J : ℝ) : Observable Site := (-(J : ℂ)) • splitProjection

theorem effective_hermitian (J : ℝ) : IsSelfAdjoint (effective J) := by
  rw [isSelfAdjoint_iff, effective, star_smul, splitProjection_projection.isSelfAdjoint.star_eq]
  simp

theorem effective_distance (J K : ℝ) : ‖effective J - effective K‖ = |J-K| := by
  rw [effective, effective, ← sub_smul (-(J : ℂ)) (-(K : ℂ)) splitProjection,
    neg_sub_neg, norm_smul, splitProjection_norm,
    mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem effective_singlet (J : ℝ) : effective J singlet = ((-J : ℝ) : ℂ) • singlet := by
  simp [effective, smul_apply, splitProjection_apply, inner_self_eq_norm_sq_to_K, norm_singlet]

theorem effective_triplets (J : ℝ) (r a c : ℂ) : effective J (triplets r a c) = 0 := by
  have h : ⟪singlet,triplets r a c⟫_ℂ = 0 := by
    simpa [evenOdd] using orthogonal 1 0 0 r a c
  simp [effective, smul_apply, splitProjection_apply, h]

def overlap (v : Bell.Space) : ℂ := b * (v (0,1) - v (1,0))
def spectator (v : Bell.Space) : Vec :=
  triplets (b * (v (0,1) + v (1,0))) (v (0,0)) (v (1,1))

theorem spectator_triplet (v : Bell.Space) : IsTriplet (spectator v) :=
  ⟨triplets_sector _ _ _, spinSq_triplets _ _ _⟩

theorem register_split (v : Bell.Space) :
    register v = overlap v • singlet + spectator v := by
  rw [register_state]
  simp [state, evenOdd, overlap, spectator]

theorem register_swapBits (v : Bell.Space) :
    register (swapBits v) = -overlap v • singlet + spectator v := by
  rw [register_split]
  simp only [overlap, spectator, swapBits_apply, add_comm (v (1,0)) (v (0,1))]
  rw [← neg_sub (v (0,1)) (v (1,0)), mul_neg]

theorem overlap_inner (v : Bell.Space) : ⟪singlet,register v⟫_ℂ = overlap v := by
  have h : ⟪singlet,spectator v⟫_ℂ = 0 := by
    unfold spectator
    simpa [evenOdd] using orthogonal 1 0 0 (b * (v (0,1) + v (1,0))) (v (0,0)) (v (1,1))
  rw [register_split, inner_add_right, h, add_zero, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_singlet]
  simp

theorem overlap_norm (v : Bell.Space) : ‖overlap v‖ ≤ ‖v‖ := by
  rw [← overlap_inner]
  simpa only [norm_singlet, one_mul, register_norm] using
    norm_inner_le_norm (𝕜 := ℂ) singlet (register v)

theorem effective_register (J : ℝ) (v : Bell.Space) :
    effective J (register v) = register (((J : ℂ)/2) • (swapBits v - v)) := by
  rw [effective, smul_apply, splitProjection_apply, overlap_inner, map_smul, map_sub,
    register_swapBits, register_split]
  module

theorem spectator_stationary (h : Hbar) (J s : ℝ) (v : Bell.Space) :
    Bounded.evolve h (effective J) s (spectator v) = spectator v := by
  have he : effective J (spectator v) = ((0 : ℝ) : ℂ) • spectator v := by
    simp [spectator, effective_triplets]
  rw [stationary_phase h he]
  simp [Spectral.phase]

theorem effective_flow (h : Hbar) (J s : ℝ) (v : Bell.Space) :
    Bounded.evolve h (effective J) s (register v) =
      overlap v • Spectral.phase h (-J) s • singlet + spectator v := by
  rw [register_split, map_add, map_smul, stationary_phase h (effective_singlet J),
    spectator_stationary]

theorem effective_error_identity (h : Hbar) (t U s J : ℝ) (v : Bell.Space) :
    Bounded.evolve h (H t U) s (register v) - Bounded.evolve h (effective J) s (register v) =
      overlap v • (Bounded.evolve h (H t U) s singlet - Spectral.phase h (-J) s • singlet) := by
  rw [effective_flow, register_split, map_add, map_smul, triplet_flow h _ _ _ (spectator_triplet v),
    add_sub_add_right_eq_sub, smul_sub]

end Dimer

end QM.Hubbard
end
