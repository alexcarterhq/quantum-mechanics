module

public import QM.Spectral.Bands

/-!
# Upper half-plane resolvent on the physical operator domain

Use the sign convention (T − z)u = y. With the complex inner product
linear in the second slot this makes Im ⟨y,u⟩ nonnegative for Im z > 0.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) {z : ℂ}

omit [CompleteSpace H] in
theorem symmetric_im (hs : T.IsSymmetric) (u : T.domain) :
    (⟪(u : H),T u⟫_ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, inner_conj_symm]
  exact hs u u

omit [CompleteSpace H] in
theorem inner_im_upper (y u : H) : (⟪y,u⟫_ℂ).im ≤ ‖y‖ * ‖u‖ :=
  (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))

omit [CompleteSpace H] in
theorem im_coercive {y u : H} {a : ℝ} (hb : a * ‖u‖ ^ 2 ≤ (⟪y,u⟫_ℂ).im) :
    a * ‖u‖ ≤ ‖y‖ := by
  by_cases hz : u = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [mul_assoc, ← sq]
  exact hb.trans (inner_im_upper y u)

include sa in
theorem resolvent_parameter (hz : 0 < z.im) : z ∈ T.resolventSet := by
  rw [← LinearPMap.IsClosed.resolventSet'_eq_resolventSet sa.isClosed]
  exact LinearPMap.IsSelfAdjoint.mem_resolventSet'_of_im_ne_zero sa hz.ne'

def responseLM (hz : 0 < z.im) : H →ₗ[ℂ] T.domain :=
  ((T.resolventLM z).comp (-LinearMap.id)).codRestrict T.domain
    (fun y => LinearPMap.resolventLM_apply_mem_domain (resolvent_parameter T sa hz) (-y))

theorem responseLM_eq (hz : 0 < z.im) (y : H) :
    T (responseLM T sa hz y) - z • (responseLM T sa hz y : H) = y := by
  apply neg_injective
  rw [neg_sub]
  exact LinearPMap.smul_resolventLM_apply_sub_apply (resolvent_parameter T sa hz) (-y)

omit [CompleteSpace H] in
theorem equation_im (hs : T.IsSymmetric) (u : T.domain) {y : H}
    (he : T u - z • (u : H) = y) : (⟪y,(u : H)⟫_ℂ).im = z.im * ‖(u : H)‖ ^ 2 := by
  rw [← he, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
    hs u u, Complex.sub_im, symmetric_im T hs u, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem responseLM_bound (hz : 0 < z.im) (y : H) :
    ‖responseLM T sa hz y‖ ≤ z.im⁻¹ * ‖y‖ := by
  rw [le_inv_mul_iff₀ hz]
  exact im_coercive (equation_im T (LinearPMap.IsSelfAdjoint.isSymmetric sa) _
    (responseLM_eq T sa hz y)).symm.le

def response (hz : 0 < z.im) : H →L[ℂ] T.domain :=
  (responseLM T sa hz).mkContinuous z.im⁻¹ (responseLM_bound T sa hz)

theorem response_eq (hz : 0 < z.im) (y : H) :
    T (response T sa hz y) = y + z • (response T sa hz y : H) :=
  sub_eq_iff_eq_add.mp (responseLM_eq T sa hz y)

theorem response_im (hz : 0 < z.im) (y : H) :
    (⟪y,(response T sa hz y : H)⟫_ℂ).im = z.im * ‖(response T sa hz y : H)‖ ^ 2 :=
  equation_im T (LinearPMap.IsSelfAdjoint.isSymmetric sa) _ (responseLM_eq T sa hz y)

end QM.Spectral
