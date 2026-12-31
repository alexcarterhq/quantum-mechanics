module

public import QM.Hubbard.DimerLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bell-state preparation with one square Hubbard pulse

The initial spin pair is up-down. The dynamical exchange gate
produces equal opposite-spin populations and a relative phase.
A left phase gate and a right spin flip give the Φ⁺ state.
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
open scoped Kronecker
local notation "jointOp" => Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ)

def upDown : Bell.Space := EuclideanSpace.single (0,1) 1

theorem upDown_register : register upDown = e 2 := by
  simp [register_eq, upDown, spins]

theorem upDown_product : Bell.IsProduct upDown := by
  refine ⟨![1,0], ![0,1], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upDown]

theorem sqrtSwap_entangles : ¬ Bell.IsProduct (sqrtSwap upDown) := by
  intro h
  have hd := Bell.product_det_zero h
  simp [sqrtSwap_apply, upDown] at hd
  rcases hd with hd|hd <;> simpa using congrArg Complex.re hd

def leftPhase : Bell.Local := !![b*(1-I), 0; 0, b*(1+I)]
def rightFlip : Bell.Local := !![0,1;1,0]

theorem phase_identity : (b*(1+I)) * (b*(1-I)) = 1 := by
  calc
    _ = (b*b) * (1-I^2) := by ring
    _ = _ := by rw [b_sq, Complex.I_sq]; norm_num

theorem leftPhase_unitary : leftPhase ∈ unitary Bell.Local := by
  rw [Unitary.mem_iff]
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, leftPhase, ← sub_eq_add_neg,
      phase_identity, mul_comm (b*(1-I)) (b*(1+I))]

theorem rightFlip_unitary : rightFlip ∈ unitary Bell.Local := by
  rw [Unitary.mem_iff]
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, rightFlip]

theorem correction : jointOp (leftPhase ⊗ₖ rightFlip) (sqrtSwap upDown) = Bell.phi := by
  have hb : (Bell.r : ℂ) = b := by simp [Bell.r, b, Boson.root]
  ext ⟨i,j⟩
  rw [matrix_entry]
  fin_cases i <;> fin_cases j <;>
    simp [leftPhase, rightFlip, sqrtSwap_apply, upDown,
      Bell.phi, hb] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

def correct : Observable Site := onsite (0 : Site) leftPhase * onsite (1 : Site) rightFlip

theorem correct_unitary : correct ∈ unitary (Observable Site) :=
  mul_mem (onsite_unitary _ leftPhase_unitary) (onsite_unitary _ rightFlip_unitary)

theorem correct_register : correct (register (sqrtSwap upDown)) = register Bell.phi := by
  rw [correct, joint_onsite, correction]

def prepare (h : Hbar) (ε : ℝ) : Observable Site :=
  correct * Bounded.evolve h (H (Real.sqrt 3 * ε) (4 * ε)) (τ h ε)

theorem prepare_unitary (h : Hbar) (ε : ℝ) : prepare h ε ∈ unitary (Observable Site) :=
  mul_mem correct_unitary (Bounded.unitary_evolve _ _ (hermitian _ _) _)

theorem prepare_phi (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    prepare h ε (e 2) = register Bell.phi := by
  rw [prepare, mul_apply_eq_comp, ← upDown_register, sqrtSwap_pulse h hε, correct_register]

theorem prepare_norm (h : Hbar) (ε : ℝ) : ‖prepare h ε (e 2)‖ = 1 := by
  rw [ContinuousLinearMap.norm_map_of_mem_unitary (prepare_unitary h ε), e_orthonormal.norm_eq_one]

theorem prepare_entangled (h : Hbar) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ v : Bell.Space, Bell.IsProduct v ∧ register v = prepare h ε (e 2) := by
  rintro ⟨v,hv,he⟩
  rw [prepare_phi h hε] at he
  exact Bell.phi_entangled (register.injective he ▸ hv)

end Dimer

end QM.Hubbard
end
