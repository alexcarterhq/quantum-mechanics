module

public import QM.Hubbard.DimerRegister
import Mathlib.Tactic.Ring

/-!
# An exact exchange gate from the interacting Hubbard Hamiltonian

A square pulse acts on the register by the identity on triplets and
by i on the split singlet. Double occupation can occur during the
pulse but vanishes exactly at the end.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (τ)
open Complex (I)

def swapBits : Bell.Space →ₗ[ℂ] Bell.Space where
  toFun v := WithLp.toLp 2 fun p : Bell.BasisIndex => v (p.2,p.1)
  map_add' v w := by ext; rfl
  map_smul' c v := by ext; rfl

def sqrtSwap : Bell.Space →ₗ[ℂ] Bell.Space where
  toFun v := WithLp.toLp 2 fun p : Bell.BasisIndex =>
    (v p + v (p.2,p.1) + I * (v p - v (p.2,p.1))) / 2
  map_add' v w := by ext; simp; ring
  map_smul' c v := by ext; simp; ring

theorem swapBits_apply (v : Bell.Space) (i j : Fin 2) : swapBits v (i,j) = v (j,i) := rfl

theorem sqrtSwap_apply (v : Bell.Space) (i j : Fin 2) : sqrtSwap v (i,j) =
    (v (i,j) + v (j,i) + I * (v (i,j) - v (j,i))) / 2 := rfl

theorem swapBits_sq (v : Bell.Space) : swapBits (swapBits v) = v := by
  ext ⟨i,j⟩
  rfl

theorem sqrtSwap_sq (v : Bell.Space) : sqrtSwap (sqrtSwap v) = swapBits v := by
  ext ⟨i,j⟩
  simp only [sqrtSwap_apply, swapBits_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem sqrtSwap_bijective : Function.Bijective sqrtSwap := by
  constructor
  · intro v w h
    rw [← swapBits_sq v, ← swapBits_sq w, ← sqrtSwap_sq v, ← sqrtSwap_sq w, h]
  intro v
  exact ⟨sqrtSwap (swapBits v), by rw [sqrtSwap_sq, swapBits_sq]⟩

theorem quarter_state (h : Hbar) {ε : ℝ} (hε : 0 < ε) (x y z r a c : ℂ) :
    Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (τ h ε) (state x y z r a c) =
      state (I*x) (I*y) (-z) r a c := by
  rw [state, map_add, ← encode_state,
    encode_flow _ _ _ _ (BoseHubbard.Dimer.state_sector _ _ _),
    BoseHubbard.Dimer.quarter_period h hε, encode_state,
    triplet_flow h _ _ _ ⟨triplets_sector _ _ _, spinSq_triplets _ _ _⟩]
  rfl

theorem sqrtSwap_pulse (h : Hbar) {ε : ℝ} (hε : 0 < ε) (v : Bell.Space) :
    Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (τ h ε) (register v) =
      register (sqrtSwap v) := by
  rw [register_state, quarter_state h hε, register_state]
  simp only [sqrtSwap_apply]
  congr 1 <;> ring

theorem swap_pulse (h : Hbar) {ε : ℝ} (hε : 0 < ε) (v : Bell.Space) :
    Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (2 * τ h ε) (register v) =
      register (swapBits v) := by
  rw [two_mul, Bounded.evolve_add, mul_apply_eq_comp,
    sqrtSwap_pulse h hε, sqrtSwap_pulse h hε, sqrtSwap_sq]

theorem no_leakage (h : Hbar) {ε : ℝ} (hε : 0 < ε) (v : Bell.Space) (p : Site) :
    Projective.weight (doublon p)
      (Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (τ h ε) (register v)) = 0 := by
  rw [sqrtSwap_pulse h hε, Projective.weight, register_doublon, norm_zero]
  norm_num

theorem sqrtSwap_norm (v : Bell.Space) : ‖sqrtSwap v‖ = ‖v‖ := by
  let h : Hbar := ⟨1, zero_lt_one⟩
  rw [← register_norm, ← sqrtSwap_pulse h (ε := 1) zero_lt_one,
    Bounded.norm_evolve h _ (hermitian _ _), register_norm]

def exchangeGate : Bell.Space ≃ₗᵢ[ℂ] Bell.Space where
  toLinearEquiv := LinearEquiv.ofBijective sqrtSwap sqrtSwap_bijective
  norm_map' := sqrtSwap_norm

theorem exchangeGate_apply (v : Bell.Space) : exchangeGate v = sqrtSwap v := rfl

end Dimer

end QM.Hubbard
end
