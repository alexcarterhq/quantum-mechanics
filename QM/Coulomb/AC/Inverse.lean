module

public import QM.Coulomb.AC.Dissipation
public import QM.Spectral.Continuation

/-!
# Invertibility of the Coulomb pencil on the full rectangle
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Compact

variable (H : HydrogenAtom 3) (w : Window) {s : ℂ}

theorem parameter_bound (hs : s ∈ box) :
    ‖(w.E : ℂ) - w.E / s‖ ≤ 2 * w.E := by
  apply (norm_sub_le _ _).trans
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.center_pos, two_mul]
  exact add_le_add le_rfl (div_le_self w.center_pos.le (norm_ge_one hs))

def control : ℝ := (‖w.shift‖ + relativeConst H) / 2 + 2 * w.E

theorem control_pos : 0 < control H w := by
  unfold control
  have := relativeConst_pos H
  have := w.center_pos
  positivity

theorem pencil_estimate (hs : s ∈ box) (y : X) :
    ‖y‖ ≤ 2 * (‖pencil H w s y‖ + control H w * ‖state H w y‖) := by
  have hy : y = pencil H w s y - ((s-1) • kineticResponse H w y +
      ((w.E : ℂ) - w.E / s) • state H w y) := by rw [pencil_apply]; abel
  have h := (congrArg norm hy).trans_le (norm_sub_le _ _)
  have h' := h.trans (add_le_add le_rfl (norm_add_le _ _))
  rw [norm_smul,norm_smul] at h'
  have hk : ‖kineticResponse H w y‖ ≤ 2 * (‖y‖ +
      (‖w.shift‖ + relativeConst H) * ‖state H w y‖) := kineticLM_bound H w y
  have h1 := mul_le_mul (box_dist hs) hk (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right (parameter_bound w hs) (norm_nonneg (state H w y))
  unfold control
  linarith

def inverseConstant : ℝ := 2 * (1 + control H w * w.δ⁻¹)

theorem inverseConstant_pos : 0 < inverseConstant H w := by
  have := w.width_pos
  have := control_pos H w
  unfold inverseConstant
  positivity

theorem pencil_estimate_uniform (hs : s ∈ box) (y : X) :
    ‖y‖ ≤ inverseConstant H w * ‖pencil H w s y‖ := by
  have h := (le_inv_mul_iff₀ w.width_pos).mpr (pencil_lower H w hs y)
  have h' := mul_le_mul_of_nonneg_left h (control_pos H w).le
  unfold inverseConstant
  linarith [pencil_estimate H w hs y]

theorem pencil_unit (hs : s ∈ box) : IsUnit (pencil H w s) := by
  have hc : ContinuousOn (pencil H w) box :=
    fun _ h => (pencil_differentiable H w (box_ne_zero h)).continuousAt.continuousWithinAt
  have hi := box_convex.isPreconnected.image (pencil H w) hc
  refine Spectral.isUnit_on_connected hi ⟨1,⟨1,box_one,pencil_one H w⟩,isUnit_one⟩
    (inverseConstant_pos H w) ?_ _ ⟨s,hs,rfl⟩
  rintro _ ⟨r,hr,rfl⟩ y
  exact pencil_estimate_uniform H w hr y

/-- The solution at complex scale s, represented in the original Hilbert space. -/
def solve (s : ℂ) (x : X) : X := state H w (Ring.inverse (pencil H w s) x)

theorem pencil_solve (hs : s ∈ box) (x : X) :
    pencil H w s (Ring.inverse (pencil H w s) x) = x :=
  congrArg (fun u : X →L[ℂ] X => u x) (Ring.mul_inverse_cancel _ (pencil_unit H w hs))

theorem solve_differentiable (hs : s ∈ box) (x : X) :
    DifferentiableAt ℂ (fun z => solve H w z x) s := by
  have hi := (differentiableAt_inverse (𝕜 := ℂ) (pencil_unit H w hs)).comp s
    (pencil_differentiable H w (box_ne_zero hs))
  exact (state H w).differentiableAt.comp s (hi.clm_apply (differentiableAt_const _))

def responsePair (x : X) (s : ℂ) := ⟪x,solve H w s x⟫_ℂ

theorem pair_differentiable (hs : s ∈ box) (x : X) :
    DifferentiableAt ℂ (responsePair H w x) s :=
  (innerSL ℂ x).differentiableAt.comp s (solve_differentiable H w hs x)

theorem pair_real {r : ℝ} (hr : r ∈ Set.Icc (1:ℝ) (9/8)) (x : X) :
    (responsePair H w x r).im = w.δ * ‖solve H w r x‖ ^ 2 := by
  have h := pencil_im_real H w r (Ring.inverse (pencil H w r) x)
  rw [pencil_solve H w (box_real hr)] at h
  exact h

theorem pair_transverse (hs : s ∈ box) (x : X) :
    (-s.im) * ‖responsePair H w x s‖ ≤ 4 / w.E * ‖x‖^2 := by
  have h := pencil_transverse H w hs (Ring.inverse (pencil H w s) x)
  rw [pencil_solve H w hs] at h
  have hh : (-s.im) * ‖solve H w s x‖ ≤ 4 / w.E * ‖x‖ := h
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm x (solve H w s x))
    (neg_nonneg.mpr (box_im hs))).trans
  linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg x)]

end QM.Coulomb.AC
