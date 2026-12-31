module

public import QM.Spectral.Resolvent

/-!
# Continuation of invertibility on a connected family of bounded operators

A uniform lower bound suffices when one member is already invertible.
No compactness hypothesis or finite-dimensional reduction is needed.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open Set

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {C : ℝ}

omit [CompleteSpace H] in
theorem inverse_bound (ha : IsUnit A) (hc : 0 ≤ C) (hb : ∀ x : H, ‖x‖ ≤ C * ‖A x‖) :
    ‖Ring.inverse A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have he : A (Ring.inverse A x) = x :=
    congrArg (fun u : H →L[ℂ] H => u x) (Ring.mul_inverse_cancel A ha)
  simpa only [he] using hb (Ring.inverse A x)

theorem isUnit_of_close (ha : IsUnit A) (hc : 0 < C) (hb : ∀ x : H, ‖x‖ ≤ C * ‖A x‖)
    (hd : dist B A < 1 / C) : IsUnit B := by
  have h : ‖(A-B) * Ring.inverse A‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left (inverse_bound ha hc.le hb) (norm_nonneg _)).trans_lt ?_
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (lt_div_iff₀ hc).mp hd
  have hu := (Units.oneSub _ h).isUnit.mul ha
  rw [Units.val_oneSub, sub_mul, one_mul, mul_assoc, Ring.inverse_mul_cancel A ha,
    mul_one, sub_sub_cancel] at hu
  exact hu

theorem isUnit_on_connected {S : Set (H →L[ℂ] H)} (hs : IsPreconnected S)
    (h0 : ∃ A ∈ S, IsUnit A) (hc : 0 < C)
    (hb : ∀ A ∈ S, ∀ x : H, ‖x‖ ≤ C * ‖A x‖) :
    ∀ A ∈ S, IsUnit A := by
  let U := {A : H →L[ℂ] H | IsUnit A}
  have hcl : closure (S ∩ U) ⊆ U := by
    intro B hB
    obtain ⟨A,⟨hA,ha⟩,hd⟩ := Metric.mem_closure_iff.mp hB (1/C) (by positivity)
    exact isUnit_of_close ha hc (hb A hA) hd
  have hcover : S ⊆ U ∪ (closure (S ∩ U))ᶜ :=
    fun B _ => or_iff_not_imp_right.mpr fun h => hcl (not_not.mp h)
  intro B hB
  by_contra hn
  have hout : B ∈ (closure (S ∩ U))ᶜ := fun h => hn (hcl h)
  obtain ⟨A,hA,ha,hout'⟩ := hs U _ Units.isOpen isClosed_closure.isOpen_compl hcover
    (show (S ∩ U).Nonempty from h0) ⟨B,hB,hout⟩
  exact hout' (subset_closure ⟨hA,ha⟩)

end QM.Spectral
