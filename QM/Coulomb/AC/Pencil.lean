module

public import QM.Coulomb.Spectrum
public import QM.Spectral.Resolvent

/-!
# A bounded operator pencil for Coulomb spectral averaging

Set u = (H − E − iδ)⁻¹ y with E,δ positive. Write K for the kinetic
energy and V for the Coulomb potential. The operator acting on y is

  F(s)y = y + (s − 1)Ku + (E − E/s)u = (sK + V − E/s − iδ)u.

This is bounded and analytic for nonzero complex s. On positive real
scales the final expression is related to H by spatial dilation.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory
open scoped InnerProductSpace SchwartzMap

theorem kinetic_core_nonnegative {d : ℕ} (Q : SpaceDQuantumSystem d)
    (u : Q.kineticOperator.domain) :
    0 ≤ (⟪u.val,Q.kineticOperator u⟫_ℂ).re := by
  obtain ⟨x,hx⟩ := u
  have hm : x ∈ SchwartzSubmodule d := kinetic_domain Q ▸ hx
  obtain ⟨f,rfl⟩ : ∃ f, schwartzIncl volume f = x := hm
  change 0 ≤ (⟪schwartzIncl volume f,Q.kineticOperator ⟨_,hx⟩⟫_ℂ).re
  rw [kinetic_form]
  exact mul_nonneg (coefficient_pos Q).le (Finset.sum_nonneg (fun _ _ =>
    integral_nonneg (fun _ => sq_nonneg _)))

theorem kinetic_nonnegative {d : ℕ} (Q : SpaceDQuantumSystem d)
    (u : Q.kineticOperator.closure.domain) :
    0 ≤ (⟪u.val,Q.kineticOperator.closure u⟫_ℂ).re := by
  simpa only [zero_mul] using lower_bound_closure (kinetic_essential Q).isClosable 0
    (by intro x; simpa only [zero_mul] using kinetic_core_nonnegative Q x) u

namespace AC

open Compact

abbrev X := SpaceDHilbertSpace 3

/-- The center and radius of an energy interval above the ionization threshold.
Only the center is required to be positive. -/
structure Window where
  E : ℝ
  δ : ℝ
  center_pos : 0 < E
  width_pos : 0 < δ

def Window.shift (w : Window) : ℂ := w.E + w.δ * Complex.I

@[simp] theorem Window.shift_im (w : Window) : w.shift.im = w.δ := by simp [Window.shift]

theorem Window.shift_pos (w : Window) : 0 < w.shift.im := w.shift_im.symm ▸ w.width_pos

variable (H : HydrogenAtom 3) (w : Window)

def base : X →L[ℂ] (hamiltonian H).domain :=
  Spectral.response _ (closure_self_adjoint H) w.shift_pos

def state : X →L[ℂ] X := (hamiltonian H).domain.subtypeL.comp (base H w)

theorem base_eq (y : X) :
    hamiltonian H (base H w y) = y + w.shift • state H w y :=
  Spectral.response_eq _ (closure_self_adjoint H) w.shift_pos y

def kineticLM : (hamiltonian H).domain →ₗ[ℂ] X :=
  H.kineticOperator.closure.toFun.comp (Submodule.inclusion (domain_eq_kinetic H).le)

theorem kineticLM_bound (y : X) :
    ‖kineticLM H (base H w y)‖ ≤ 2 * (‖y‖ + (‖w.shift‖ + relativeConst H) * ‖state H w y‖) := by
  apply (kineticPart_bound H (base H w y)).trans
  rw [base_eq]
  have h := norm_add_le y (w.shift • state H w y)
  rw [norm_smul] at h
  change 2 * (_ + relativeConst H * ‖state H w y‖) ≤ _
  linarith

def kineticResponse : X →L[ℂ] X :=
  ((kineticLM H).comp (base H w).toLinearMap).mkContinuous
    (2 * (1 + (‖w.shift‖ + relativeConst H) * ‖state H w‖)) (by
      intro y
      refine (kineticLM_bound H w y).trans ?_
      have hm := mul_le_mul_of_nonneg_left ((state H w).le_opNorm y)
        (add_nonneg (norm_nonneg w.shift) (relativeConst_pos H).le)
      linarith)

def pencil (s : ℂ) : X →L[ℂ] X :=
  1 + (s - 1) • kineticResponse H w + ((w.E : ℂ) - w.E / s) • state H w

@[simp] theorem pencil_one : pencil H w 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  change y + ((1:ℂ) - 1) • kineticResponse H w y +
    ((w.E : ℂ) - w.E / (1:ℂ)) • state H w y = y
  simp

theorem pencil_apply (s : ℂ) (y : X) :
    pencil H w s y = y + (s - 1) • kineticResponse H w y +
      ((w.E : ℂ) - w.E / s) • state H w y := rfl

theorem pencil_equation (s : ℂ) (y : X) :
    pencil H w s y = hamiltonian H (base H w y) + (s - 1) • kineticResponse H w y -
      ((w.E : ℂ) / s + w.δ * Complex.I) • state H w y := by
  rw [pencil_apply, base_eq, Window.shift]
  simp only [add_smul, sub_smul]
  abel

theorem pencil_differentiable {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (pencil H w) s := by
  unfold pencil
  fun_prop (disch := assumption)

end AC
end QM.Coulomb
