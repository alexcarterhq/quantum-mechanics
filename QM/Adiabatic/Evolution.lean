module

public import QM.Dynamics
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Norm conservation for time-dependent, bounded Hamiltonians

Only pointwise self-adjointness is needed to compare strong solutions.
The explicit rotating-spin construction below supplies existence separately.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open scoped InnerProductSpace
open Complex (I)
open ContinuousLinearMap (adjoint_inner_right star_eq_adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def IsSolution (h : Hbar) (H : ℝ → E →L[ℂ] E) (ψ : ℝ → E) : Prop :=
  ∀ t, HasDerivAt ψ (Bounded.generator h (H t) (ψ t)) t

variable {h : Hbar} {H : ℝ → E →L[ℂ] E} {ψ φ : ℝ → E}

theorem IsSolution.sub (hψ : IsSolution h H ψ) (hφ : IsSolution h H φ) :
    IsSolution h H (fun t => ψ t - φ t) := by
  intro t
  rw [map_sub]
  exact (hψ t).sub (hφ t)

theorem IsSolution.schrodinger (hψ : IsSolution h H ψ) (t : ℝ) :
    (I * (h.val : ℂ)) • deriv ψ t = H t (ψ t) := by
  have hn := Complex.ofReal_ne_zero.mpr h.property.ne'
  have hi : I * (h.val : ℂ) * (-I / (h.val : ℂ)) = 1 := by
    field_simp
    simp
  rw [(hψ t).deriv, Bounded.generator, smul_apply, smul_smul, hi, one_smul]

variable [CompleteSpace E]

theorem IsSolution.norm_sq_derivative (hψ : IsSolution h H ψ)
    (hH : ∀ t, IsSelfAdjoint (H t)) (t : ℝ) :
    HasDerivAt (fun s => ‖ψ s‖ ^ 2) 0 t := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hs := adjoint_inner_right (Bounded.generator h (H t)) (ψ t) (ψ t)
  rw [← star_eq_adjoint, Bounded.star_generator h (H t) (hH t),
    neg_apply, inner_neg_right,
    ← inner_conj_symm (Bounded.generator h (H t) (ψ t)) (ψ t)] at hs
  have hr := congrArg Complex.re hs
  rw [Complex.neg_re, Complex.conj_re] at hr
  refine (hψ t).norm_sq.congr_deriv ?_
  change 2 * (⟪ψ t, Bounded.generator h (H t) (ψ t)⟫_ℂ).re = 0
  linarith

theorem IsSolution.norm_eq (hψ : IsSolution h H ψ)
    (hH : ∀ t, IsSelfAdjoint (H t)) (t s : ℝ) : ‖ψ t‖ = ‖ψ s‖ := by
  have hd := hψ.norm_sq_derivative hH
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s)

/-- Equality at any common time determines the entire trajectory. -/
theorem IsSolution.unique (hψ : IsSolution h H ψ) (hφ : IsSolution h H φ)
    (hH : ∀ t, IsSelfAdjoint (H t)) (s : ℝ) (hs : ψ s = φ s) : ψ = φ := by
  funext t
  have hn := (hψ.sub hφ).norm_eq hH t s
  rw [hs, sub_self, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end QM.Adiabatic
end
