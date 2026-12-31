module

public import QM.Adiabatic.Connection
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness of parallel lifts

A horizontal lift lies in the moving subspace and its velocity is
orthogonal to that subspace. The difference of any two lifts is itself
horizontal, so its norm is constant. This gives uniqueness even without
assuming a derivative of the projection field.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint_inner_right star_eq_adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Horizontal (P : ℝ → E →L[ℂ] E) (ψ : ℝ → E) : Prop where
  smooth : Differentiable ℝ ψ
  fixed : ∀ t, P t (ψ t) = ψ t
  normal : ∀ t, P t (deriv ψ t) = 0

variable {P : ℝ → E →L[ℂ] E} {ψ φ : ℝ → E}

theorem Horizontal.sub (a : Horizontal P ψ) (b : Horizontal P φ) :
    Horizontal P (fun t => ψ t - φ t) where
  smooth := a.smooth.sub b.smooth
  fixed t := by rw [map_sub, a.fixed, b.fixed]
  normal t := by
    change P t (deriv (ψ - φ) t) = 0
    rw [((a.smooth t).hasDerivAt.sub (b.smooth t).hasDerivAt).deriv,
      map_sub, a.normal, b.normal, sub_zero]

variable [CompleteSpace E]

theorem Horizontal.inner_zero (a : Horizontal P ψ) (hp : ∀ t, IsSelfAdjoint (P t)) (t : ℝ) :
    ⟪ψ t, deriv ψ t⟫_ℂ = 0 := by
  have h := adjoint_inner_right (P t) (ψ t) (deriv ψ t)
  rw [← star_eq_adjoint, (hp t).star_eq, a.fixed, a.normal, inner_zero_right] at h
  exact h.symm

theorem Horizontal.norm_sq_derivative (a : Horizontal P ψ) (hp : ∀ t, IsSelfAdjoint (P t))
    (t : ℝ) : HasDerivAt (fun s => ‖ψ s‖ ^ 2) 0 t := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  refine (a.smooth t).hasDerivAt.norm_sq.congr_deriv ?_
  change 2 * (⟪ψ t, deriv ψ t⟫_ℂ).re = 0
  rw [a.inner_zero hp, Complex.zero_re, mul_zero]

theorem Horizontal.norm_eq (a : Horizontal P ψ) (hp : ∀ t, IsSelfAdjoint (P t)) (t s : ℝ) :
    ‖ψ t‖ = ‖ψ s‖ := by
  have hd := a.norm_sq_derivative hp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s)

theorem Horizontal.unique (a : Horizontal P ψ) (b : Horizontal P φ)
    (hp : ∀ t, IsSelfAdjoint (P t)) (s : ℝ) (h : ψ s = φ s) : ψ = φ := by
  funext t
  have hn := (a.sub b).norm_eq hp t s
  rw [h, sub_self, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end QM.Adiabatic
end
