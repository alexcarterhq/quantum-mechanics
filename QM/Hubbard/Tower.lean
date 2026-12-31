module

public import QM.Hubbard.Eta
public import QM.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Exact pair towers and their real-time phases

First derive a general raising identity for any input eigenvector.
On the vacuum this gives the unnormalized vectors (η⁺)^n |0⟩ and
their energy, particle number and double occupation. Nonvanishing
and normalization are established separately.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

section Raising
variable {M : Type*} [Fintype M]

theorem raised_eigen {H R : Op M} {x : Space M} {E r : ℂ}
    (hr : bracket H R = r • R) (he : H x = E • x) :
    H (R x) = (E + r) • R x := by
  rw [bracket_apply, hr, he, map_smul, smul_apply, add_smul]

theorem raised_iterate {H R : Op M} {x : Space M} {E r : ℂ}
    (hr : bracket H R = r • R) (he : H x = E • x) (n : ℕ) :
    H ((R ^ n) x) = (E + n * r) • (R ^ n) x := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, raised_eigen hr ih, Nat.cast_succ]
    congr 1
    ring

theorem stationary_phase (h : Hbar) {H : Op M} {x : Space M} {E : ℝ}
    (he : H x = (E : ℂ) • x) (s : ℝ) :
    Bounded.evolve h H s x = Spectral.phase h E s • x := by
  have hs : Bounded.IsSolution h H (fun t => Spectral.phase h E t • x) := by
    intro t
    rw [Bounded.generator, smul_apply, map_smul, he, smul_smul, smul_smul]
    convert (Spectral.phase_derivative h E t).smul_const x using 1
    congr 1
    ring
  exact Bounded.evolve_eq_of_solution h H x hs (by simp) s

end Raising

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {G : Bonds ι} {χ : ι → ℂ}

def tower (χ : ι → ℂ) (n : ℕ) : State ι := (etaPlus χ ^ n) (vacuum (Mode ι))

@[simp] theorem tower_zero (χ : ι → ℂ) : tower χ 0 = vacuum (Mode ι) := by
  rw [tower, pow_zero]
  rfl

theorem tower_succ (χ : ι → ℂ) (n : ℕ) :
    tower χ (n+1) = etaPlus χ (tower χ n) := by
  rw [tower, pow_succ']
  rfl

theorem number_tower (χ : ι → ℂ) (n : ℕ) :
    number (Mode ι) (tower χ n) = (2 * (n : ℂ)) • tower χ n := by
  induction n with
  | zero => simp [vacuum, number_ket]
  | succ n ih =>
    rw [tower_succ, bracket_apply, number_eta, add_apply, ih, map_smul, Nat.cast_succ]
    module

theorem interaction_tower (χ : ι → ℂ) (n : ℕ) :
    interaction ι (tower χ n) = (n : ℂ) • tower χ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tower_succ, bracket_apply, interaction_eta, ih, map_smul, Nat.cast_succ, add_smul,
      one_smul]

theorem kinetic_tower (hc : Staggered G χ) (t : Couplings ι) (n : ℕ) :
    kinetic G t (tower χ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tower_succ, bracket_apply, kinetic_eta hc, ih, map_zero, zero_add]
    rfl

theorem energy_tower (hc : Staggered G χ) (t : Couplings ι) (U : ℝ) (n : ℕ) :
    hamiltonian G t U (tower χ n) = ((n * U : ℝ) : ℂ) • tower χ n := by
  rw [hamiltonian, add_apply, kinetic_tower hc, zero_add, smul_apply, interaction_tower,
    smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]

theorem grand_tower (hc : Staggered G χ) (t : Couplings ι) (U μ : ℝ) (n : ℕ) :
    grand G t U μ (tower χ n) = ((n * (U - 2*μ) : ℝ) : ℂ) • tower χ n := by
  have hz : grand G t U μ (vacuum (Mode ι)) = (0 : ℂ) • vacuum (Mode ι) := by simp
  simpa only [tower, zero_add, Complex.ofReal_mul, Complex.ofReal_natCast] using
    raised_iterate (grand_eta hc t U μ) hz n

theorem evolve_tower (hc : Staggered G χ) (t : Couplings ι) (U μ : ℝ) (n : ℕ)
    (h : Hbar) (s : ℝ) :
    Bounded.evolve h (grand G t U μ) s (tower χ n) =
      Spectral.phase h (n * (U - 2*μ)) s • tower χ n :=
  stationary_phase h (grand_tower hc t U μ n) s

end QM.Hubbard
end
