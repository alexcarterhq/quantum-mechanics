module

public import QM.Hubbard.DimerReadout
public import QM.Bell
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Two qubits encoded as singly occupied sites

The left spin is the first qubit. Spin up means zero on each site.
The image is exactly the subspace of two fermions with no onsite pair.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

def spins (a x y d : ℂ) : Vec := a • e 4 + x • e 2 + y • e 3 + d • e 5

theorem spins_state (a x y d : ℂ) :
    spins a x y d = state (b*(x-y)) 0 0 (b*(x+y)) a d := by
  rw [expanded, spins]
  have h₁ : b * (b*(x-y)+b*(x+y)) = x := by
    rw [← mul_add, ← mul_assoc, b_sq]
    ring
  have h₂ : b * (b*(x+y)-b*(x-y)) = y := by
    rw [← mul_sub, ← mul_assoc, b_sq]
    ring
  rw [h₁, h₂]
  module

theorem spins_inner (a x y d a' x' y' d' : ℂ) :
    ⟪spins a x y d, spins a' x' y' d'⟫_ℂ =
      conj a*a' + conj x*x' + conj y*y' + conj d*d' := by
  simp [spins, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e_inner,
    e_orthonormal.norm_eq_one]
  ring

theorem spins_norm (a x y d : ℂ) :
    ‖spins a x y d‖ ^ 2 = ‖a‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), spins_inner]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.add_re, Complex.ofReal_re]

def register : Bell.Space →ₗᵢ[ℂ] Vec where
  toFun v := spins (v (0,0)) (v (0,1)) (v (1,0)) (v (1,1))
  map_add' v w := by
    simp [spins]
    module
  map_smul' c v := by simp [spins, smul_add, smul_smul]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖spins (v (0,0)) (v (0,1)) (v (1,0)) (v (1,1))‖ ^ 2 = _
    rw [spins_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    ring

theorem register_eq (v : Bell.Space) :
    register v = spins (v (0,0)) (v (0,1)) (v (1,0)) (v (1,1)) := rfl

theorem register_state (v : Bell.Space) :
    register v = state (b * (v (0,1) - v (1,0))) 0 0 (b * (v (0,1) + v (1,0)))
      (v (0,0)) (v (1,1)) := by rw [register_eq, spins_state]

theorem register_sector (v : Bell.Space) : register v ∈ twoSpace := by
  rw [register_state]
  exact state_sector _ _ _ _ _ _

theorem register_doublon (v : Bell.Space) (p : Site) : doublon p (register v) = 0 := by
  rw [register_state]
  fin_cases p <;> simp [doublon_left, doublon_right]

theorem register_iff (v : Vec) :
    (∃ w : Bell.Space, register w = v) ↔ v ∈ twoSpace ∧ ∀ p : Site, doublon p v = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨register_sector _, register_doublon _⟩
  rintro ⟨hv, hd⟩
  obtain ⟨x,y,z,r,s,u,rfl⟩ := sector_state hv
  have hl := hd 0
  have hr := hd 1
  rw [doublon_left] at hl
  rw [doublon_right] at hr
  let w : Bell.Space := WithLp.toLp 2 fun p : Bell.BasisIndex =>
    !![s, b*(x+r); b*(r-x), u] p.1 p.2
  refine ⟨w, ?_⟩
  rw [register_eq, expanded, hl, hr]
  change spins s (b*(x+r)) (b*(r-x)) u = _
  rw [spins]
  module

theorem register_norm (v : Bell.Space) : ‖register v‖ = ‖v‖ := register.norm_map _

end Dimer

end QM.Hubbard
end
