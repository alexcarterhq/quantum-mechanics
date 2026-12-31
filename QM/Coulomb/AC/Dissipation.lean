module

public import QM.Coulomb.AC.Rectangle

/-!
# Positivity in the lower half-plane
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb.AC

open QuantumMechanics MeasureTheory Filter
open scoped InnerProductSpace Topology

open Compact

variable (H : HydrogenAtom 3) (w : Window) {s : ℂ}

theorem kinetic_pair (y : X) :
    (⟪kineticResponse H w y, state H w y⟫_ℂ).im = 0 ∧
    0 ≤ (⟪kineticResponse H w y, state H w y⟫_ℂ).re := by
  let u := Submodule.inclusion (domain_eq_kinetic H).le (base H w y)
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric
    (LinearPMap.isEssentiallySelfAdjoint_def.mp (kinetic_essential H.toSpaceDQuantumSystem))
  change (⟪H.kineticOperator.closure u,u.val⟫_ℂ).im = 0 ∧
    0 ≤ (⟪H.kineticOperator.closure u,u.val⟫_ℂ).re
  rw [hs u u]
  exact ⟨Spectral.symmetric_im _ hs u,kinetic_nonnegative _ u⟩

theorem pencil_im (s : ℂ) (y : X) :
    (⟪pencil H w s y,state H w y⟫_ℂ).im =
      w.δ * ‖state H w y‖^2 + (-s.im) *
        ((⟪kineticResponse H w y,state H w y⟫_ℂ).re +
        w.E / ‖s‖^2 * ‖state H w y‖^2) := by
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric (closure_self_adjoint H)
  have he : (⟪hamiltonian H (base H w y),state H w y⟫_ℂ).im = 0 := by
    change (⟪hamiltonian H (base H w y),(base H w y).val⟫_ℂ).im = 0
    rw [hs (base H w y) (base H w y)]
    exact Spectral.symmetric_im _ hs _
  rw [pencil_equation,inner_sub_left,inner_add_left,inner_smul_left,inner_smul_left,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.sub_im, Complex.add_im, he, Complex.mul_im, Complex.mul_im,
    (kinetic_pair H w y).1, Complex.conj_im, Complex.conj_im, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.div_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    Complex.normSq_eq_norm_sq]
  ring

theorem pencil_im_real (r : ℝ) (y : X) :
    (⟪pencil H w r y,state H w y⟫_ℂ).im = w.δ * ‖state H w y‖^2 := by
  rw [pencil_im,Complex.ofReal_im,neg_zero,zero_mul,add_zero]

theorem pencil_im_le (hs : s ∈ box) (y : X) :
    (w.δ + (-s.im) * (w.E / ‖s‖^2)) * ‖state H w y‖^2 ≤
      (⟪pencil H w s y,state H w y⟫_ℂ).im := by
  rw [pencil_im, add_mul, mul_assoc (-s.im)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (kinetic_pair H w y).2) (neg_nonneg.mpr (box_im hs)))

theorem pencil_lower (hs : s ∈ box) (y : X) :
    w.δ * ‖state H w y‖ ≤ ‖pencil H w s y‖ := by
  have h := Spectral.im_coercive (pencil_im_le H w hs y)
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (neg_nonneg.mpr (box_im hs))
      (div_nonneg w.center_pos.le (sq_nonneg _)))) (norm_nonneg _)) h

/-- A width-independent bound once the scale leaves the real axis. -/
theorem pencil_transverse (hs : s ∈ box) (y : X) :
    (-s.im) * ‖state H w y‖ ≤ (4/w.E) * ‖pencil H w s y‖ := by
  have h := Spectral.im_coercive (pencil_im_le H w hs y)
  have hp : 0 < ‖s‖ ^ 2 := pow_pos (zero_lt_one.trans_le (norm_ge_one hs)) 2
  have hs2 : ‖s‖ ^ 2 ≤ 4 := by
    nlinarith [box_norm hs, norm_nonneg s]
  have hc : (-s.im) * (w.E / 4) ≤ w.δ + (-s.im) * (w.E / ‖s‖^2) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left w.center_pos.le hp hs2)
      (neg_nonneg.mpr (box_im hs))).trans (le_add_of_nonneg_left w.width_pos.le)
  have hf := (mul_le_mul_of_nonneg_right hc (norm_nonneg (state H w y))).trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ w.center_pos]
  linarith

end QM.Coulomb.AC
