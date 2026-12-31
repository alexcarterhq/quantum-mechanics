module

public import QM.Hubbard.DimerFlow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Double occupation as a projection and leakage from the split singlet -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open Boson.BeamSplitter (oneEach bothLeft bothRight)
open scoped lp

open BoseHubbard.Dimer (pairChance τ)

theorem doublon_e (p : Site) (i : Fin 6) :
    doublon p (e i) = if i.val = p.val then e i else 0 := by
  have hp : (up p ∈ cfg i ∧ down p ∈ cfg i) ↔ i.val = p.val := by
    fin_cases p <;> fin_cases i <;> decide
  rw [e, doublon_ket, if_congr hp rfl rfl]

theorem doublon_left (x y z r s u : ℂ) :
    doublon (0 : Site) (state x y z r s u) = (b * (y+z)) • e 0 := by
  rw [expanded]
  norm_num [doublon_e]

theorem doublon_right (x y z r s u : ℂ) :
    doublon (1 : Site) (state x y z r s u) = (b * (y-z)) • e 1 := by
  rw [expanded]
  norm_num [doublon_e]

theorem left_weight (x y z r s u : ℂ) :
    Projective.weight (doublon 0) (state x y z r s u) = ‖y + z‖ ^ 2 / 2 := by
  rw [Projective.weight, doublon_left, norm_smul, norm_mul, mul_pow, mul_pow, b_norm_sq,
    e_orthonormal.norm_eq_one]
  ring

theorem right_weight (x y z r s u : ℂ) :
    Projective.weight (doublon 1) (state x y z r s u) = ‖y - z‖ ^ 2 / 2 := by
  rw [Projective.weight, doublon_right, norm_smul, norm_mul, mul_pow, mul_pow, b_norm_sq,
    e_orthonormal.norm_eq_one]
  ring

theorem encode_measurements {v : BSpace} (hv : v ∈ BTwo) :
    Projective.weight (doublon 0) (encode v) =
        Projective.weight (Boson.modeEvent 0 2) v ∧
    Projective.weight (doublon 1) (encode v) =
        Projective.weight (Boson.modeEvent 0 0) v := by
  rw [BoseHubbard.Dimer.sector_state hv, encode_state, ← evenOdd_state,
    left_weight, right_weight, BoseHubbard.Dimer.left_weight, BoseHubbard.Dimer.right_weight]
  exact ⟨rfl, rfl⟩

theorem norm_singlet : ‖singlet‖ = 1 := by
  rw [← encode_separated, encode_norm, Boson.norm_ket]
  rw [← BoseHubbard.Dimer.separated_state]
  exact BoseHubbard.Dimer.state_sector _ _ _

/-- Probability of an onsite pair at either specified site,
starting with the normalized spin singlet on distinct sites. -/
theorem singlet_statistics (h : Hbar) (t U s : ℝ) (p : Site) :
    Projective.weight (doublon p) (Bounded.evolve h (H t U) s singlet) =
      pairChance h t U s / 2 := by
  rw [flow_separated, Projective.weight, map_smul, norm_smul, Spectral.phase_norm, one_mul]
  change Projective.weight (doublon p) (evenOdd _ _ _) = _
  rw [← evenOdd_state]
  fin_cases p <;> simp [left_weight, right_weight, BoseHubbard.Dimer.mix_sq]

theorem singlet_suppression (h : Hbar) (t U s : ℝ) (hu : U ≠ 0) :
    let v := Bounded.evolve h (H t U) s singlet
    Projective.weight (doublon 0) v + Projective.weight (doublon 1) v ≤
      16 * t ^ 2 / U ^ 2 := by
  dsimp only
  rw [singlet_statistics, singlet_statistics, add_halves]
  exact BoseHubbard.Dimer.pairChance_bound h t U s hu

theorem pair_superposition_statistics (h : Hbar) {ε : ℝ} (hε : 0 < ε) (p : Site) :
    Projective.weight (doublon p)
      (Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (τ h ε) (e 0)) = 1 / 2 := by
  rw [pair_superposition h hε, Projective.weight, map_add, map_smul, map_smul, doublon_e, doublon_e]
  fin_cases p <;> norm_num [norm_smul, e_orthonormal.norm_eq_one, div_pow,
    Complex.sq_norm, Complex.normSq_apply]

end Dimer

end QM.Hubbard
end
