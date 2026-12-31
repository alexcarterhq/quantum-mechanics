module

public import QM.Hubbard.Analyzer
public import QM.Hubbard.DimerPreparation
public import QM.Perturbation
import Mathlib.Tactic.Module

/-! # Joint errors in hopping, interaction, duration and input ket -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open BoseHubbard.Dimer (τ)

theorem move_bound : ‖move‖ ≤ 2 := by
  have hu : up (0 : Site) ≠ up (1 : Site) := by decide
  have hd : down (0 : Site) ≠ down (1 : Site) := by decide
  rw [move, bond]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (square_projection_norm (hopping_selfAdjoint _ _) (hopping_square_projection hu))
    (square_projection_norm (hopping_selfAdjoint _ _) (hopping_square_projection hd))).trans_eq
      (by norm_num)

theorem interaction_bound : ‖interaction Site‖ ≤ 2 := by
  rw [interaction, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (projection_norm (doublon_projection _))
    (projection_norm (doublon_projection _))).trans_eq (by norm_num))

theorem H_sub (t U t' U' : ℝ) :
    H t U - H t' U' = (-(↑(t-t') : ℂ)) • move + (↑(U-U') : ℂ) • interaction Site := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply, add_apply, smul_apply, smul_apply, H_apply, H_apply, Complex.ofReal_sub,
    Complex.ofReal_sub]
  module

theorem H_distance (t U t' U' : ℝ) : ‖H t U - H t' U'‖ ≤ 2 * (|t-t'| + |U-U'|) := by
  rw [H_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left move_bound (abs_nonneg _))
    (mul_le_mul_of_nonneg_left interaction_bound (abs_nonneg _))).trans_eq ?_
  ring

theorem H_scaled (s t U : ℝ) : H (s*t) (s*U) = (s : ℂ) • H t U := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply, H_apply, H_apply, Complex.ofReal_mul, Complex.ofReal_mul]
  module

theorem pulse_areas (h : Hbar) (t U s : ℝ) :
    Bounded.evolve h (H t U) s = Bounded.evolve h (H (s*t) (s*U)) 1 := by
  rw [Bounded.evolve, Bounded.evolve, one_smul, H_scaled, Bounded.generator,
    Bounded.generator, ← Complex.coe_smul, smul_comm]

theorem area_error (h : Hbar) (t U s t' U' s' : ℝ) (v : Vec) (hv : ‖v‖ = 1) :
    ‖Bounded.evolve h (H t U) s v - Bounded.evolve h (H t' U') s' v‖ ≤
      2 * (|s*t - s'*t'| + |s*U - s'*U'|) / h.val := by
  rw [pulse_areas h t, pulse_areas h t' U' s']
  refine (Perturbation.state_bound h _ _ (hermitian _ _) (hermitian _ _) 1 v).trans ?_
  rw [hv, abs_one, mul_one, mul_one]
  exact div_le_div_of_nonneg_right (H_distance _ _ _ _) h.property.le

def prepared (h : Hbar) (t U s : ℝ) (v : Vec) : Vec :=
  correct (Bounded.evolve h (H t U) s v)

theorem prepared_norm (h : Hbar) (t U s : ℝ) (v : Vec) : ‖prepared h t U s v‖ = ‖v‖ := by
  rw [prepared, ContinuousLinearMap.norm_map_of_mem_unitary correct_unitary,
    Bounded.norm_evolve h _ (hermitian _ _)]

/-- Dimensionless bound on vector error for an arbitrary initial state.
The correction gates are exact, with independent errors in both pulse areas. -/
def preparationBudget (h : Hbar) (t U s ε : ℝ) (v : Vec) : ℝ :=
  ‖v-e 2‖ + 2 * (|s*t - τ h ε * (Real.sqrt 3 * ε)| + |s*U - τ h ε * (4*ε)|) / h.val

theorem preparation_error (h : Hbar) (t U s : ℝ) {ε : ℝ} (hε : 0 < ε) (v : Vec) :
    ‖prepared h t U s v - register Bell.phi‖ ≤ preparationBudget h t U s ε v := by
  rw [← prepare_phi h hε, prepare, mul_apply_eq_comp, prepared, ← map_sub,
    ContinuousLinearMap.norm_map_of_mem_unitary correct_unitary]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Bounded.evolve h (H t U) s (e 2)) _).trans ?_
  rw [← map_sub, Bounded.norm_evolve h _ (hermitian _ _)]
  exact add_le_add le_rfl (area_error _ _ _ _ _ _ _ _ (e_orthonormal.norm_eq_one _))

end Dimer

end QM.Hubbard
end
