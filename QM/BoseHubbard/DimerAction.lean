module

public import QM.BoseHubbard.Dimer
public import QM.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Reduction of the actual dimer Hamiltonian to the even and odd sectors -/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Dimer

open Boson.BeamSplitter

theorem energy_ket (J U : ℝ) (n : Occupation Mode) :
    energy J U (e n) = (-(J : ℂ)) • transfer 0 1 (e n) +
      (-(J : ℂ)) • transfer 1 0 (e n) + (interaction (sites U) n : ℂ) • e n := by
  simp [energy, matrix_apply, dGammaCore_apply, Fin.sum_univ_two, hopping]

theorem energy_left (J U : ℝ) :
    energy J U (e bothLeft) = (-(J : ℂ) * root 2) • separated + (U : ℂ) • e bothLeft := by
  have he : interaction (sites U) bothLeft = U := by
    norm_num [interaction, sites, Fin.sum_univ_two, bothLeft, up, Pi.single_apply]
  have ht : transfer (1 : Mode) 0 (e bothLeft) = root 2 • separated := by
    rw [transfer_e, bothLeft, down_up, up_self, up_self,
      up_other (by decide : (0 : Mode) ≠ 1), up_up 1 0]
    simp [separated, oneEach]
  have hz : transfer (0 : Mode) 1 (e bothLeft) = 0 := by
    rw [transfer_e, bothLeft, up_other (by decide : (0 : Mode) ≠ 1), up_other (by decide)]
    simp
  rw [energy_ket, he, ht, hz, smul_zero, zero_add, smul_smul]

theorem energy_right (J U : ℝ) :
    energy J U (e bothRight) = (-(J : ℂ) * root 2) • separated + (U : ℂ) • e bothRight := by
  have he : interaction (sites U) bothRight = U := by
    norm_num [interaction, sites, Fin.sum_univ_two, bothRight, up, Pi.single_apply]
  have ht : transfer (0 : Mode) 1 (e bothRight) = root 2 • separated := by
    rw [transfer_e, bothRight, down_up, up_self, up_self,
      up_other (by decide : (1 : Mode) ≠ 0)]
    simp [separated, oneEach]
  have hz : transfer (1 : Mode) 0 (e bothRight) = 0 := by
    rw [transfer_e, bothRight, up_other (by decide : (1 : Mode) ≠ 0), up_other (by decide)]
    simp
  rw [energy_ket, he, ht, hz, smul_zero, add_zero, smul_smul]

theorem energy_separated (J U : ℝ) :
    energy J U separated = (-2 * (J : ℂ)) • plus := by
  have he : interaction (sites U) oneEach = 0 := by
    simp [interaction, sites, Fin.sum_univ_two, oneEach, up, Pi.single_apply]
  have hl : transfer (0 : Mode) 1 (e oneEach) = root 2 • e bothLeft := by
    rw [transfer_e, oneEach, up_up 0 1, down_up, up_self, up_self,
      up_other (by decide : (0 : Mode) ≠ 1)]
    simp [bothLeft]
  have hr : transfer (1 : Mode) 0 (e oneEach) = root 2 • e bothRight := by
    rw [transfer_e, oneEach, down_up, up_self, up_self, up_other (by decide : (1 : Mode) ≠ 0)]
    simp [bothRight]
  rw [separated, energy_ket, he, hl, hr, Complex.ofReal_zero, zero_smul, add_zero,
    plus, b]
  module

theorem energy_plus (J U : ℝ) :
    energy J U plus = (-2 * (J : ℂ)) • separated + (U : ℂ) • plus := by
  have he : b * (-(J : ℂ) * root 2) = -(J : ℂ) := by
    rw [mul_left_comm, mul_comm b, root_mul_b, mul_one]
  rw [plus, map_smul, map_add, energy_left, energy_right]
  simp only [smul_add, smul_smul, he]
  module

/-- The odd state is an exact eigenvector for arbitrary hopping. -/
theorem energy_minus (J U : ℝ) : energy J U minus = (U : ℂ) • minus := by
  rw [minus, map_smul, map_sub, energy_left, energy_right]
  module

/-- The even subspace carries the matrix [[0,−2J],[−2J,U]].
The odd subspace carries the scalar U. -/
theorem energy_state (J U : ℝ) (x y z : ℂ) :
    energy J U (state x y z) = state (-2 * J * y) (-2 * J * x + U * y) (U * z) := by
  rw [state, state, map_add, map_add, map_smul, map_smul, map_smul,
    energy_separated, energy_plus, energy_minus]
  module

theorem energy_on_core (J U : ℝ) (v : core Mode) :
    hamiltonian (hopping J) (sites U) ⟨v.val,
      core_le (hopping J) (sites U) v.property⟩ = (energy J U v : Space Mode) :=
  on_core _ _ _

theorem flow_eigenvector (h : Hbar) (J U : ℝ) (v : core Mode) (E : ℝ)
    (he : energy J U v = (E : ℂ) • v) (t : ℝ) :
    flow h J U t v.val = Spectral.phase h E t • v.val := by
  let x : (hamiltonian (hopping J) (sites U)).domain :=
    ⟨v.val, core_le _ _ v.property⟩
  have hx : hamiltonian (hopping J) (sites U) x = (E : ℂ) • x.val :=
    (energy_on_core J U v).trans (congrArg Subtype.val he)
  exact Spectral.evolve_eigenvector _ (selfAdjoint (hermitian J) (sites U)) h x E hx t

theorem flow_minus (h : Hbar) (J U t : ℝ) :
    flow h J U t minus.val = Spectral.phase h U t • minus.val :=
  flow_eigenvector h J U minus U (energy_minus J U) t

end Dimer

end QM.BoseHubbard
end
