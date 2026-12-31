module

public import QM.Spectral.CyclicApproximation

/-!
# Regularized spectral inversion
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set WOTSpectralMeasure ContinuousLinearMapWOT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- On the event where the symbol is small its multiplier has small norm. -/
theorem boundedIntegral_small_event {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) {δ : ℝ} (hd : 0 < δ) (v : H) :
    ‖event T sa {r | ‖f r‖ < δ} ((resolution T sa).boundedIntegral f hf hb v)‖ ≤
      δ * ‖v‖ := by
  let A := {r | ‖f r‖ < δ}
  let e := A.indicator (fun _ => (1 : ℂ))
  have ha : MeasurableSet A := measurableSet_lt hf.norm measurable_const
  have he : Measurable e := measurable_const.indicator ha
  have hbe : ∃ C : ℝ, ∀ r, ‖e r‖ ≤ C := by
    refine ⟨1,fun r => ?_⟩
    by_cases hr : r ∈ A <;> simp [e,hr]
  have hbd : ∀ r, ‖(e * f) r‖ ≤ δ := by
    intro r
    by_cases hr : r ∈ A
    · simpa only [Pi.mul_apply,e,indicator_of_mem hr,one_mul] using
        (show ‖f r‖ < δ from hr).le
    · simpa only [Pi.mul_apply,e,indicator_of_notMem hr,zero_mul,norm_zero] using hd.le
  have h := boundedIntegral_estimate T sa (he.mul hf) hd.le hbd v
  rw [boundedIntegral_mul _ he hf hbe hb, boundedIntegral_indicator _ ha] at h
  exact h

/-- Multiplying by the reciprocal outside a small window recovers precisely
the complementary part of the original vector. -/
theorem boundedIntegral_cutoff {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) {δ : ℝ} (hd : 0 < δ) :
    ∃ (g : ℝ → ℂ) (hg : Measurable g) (hbg : ∀ r, ‖g r‖ ≤ δ⁻¹), ∀ v : H,
      (resolution T sa).boundedIntegral g hg ⟨δ⁻¹,hbg⟩
        ((resolution T sa).boundedIntegral f hf hb v) =
          v - event T sa {r | ‖f r‖ < δ} v := by
  let A := {r | ‖f r‖ < δ}
  let g := Aᶜ.indicator (fun r => (f r)⁻¹)
  have ha : MeasurableSet A := measurableSet_lt hf.norm measurable_const
  have hg : Measurable g := hf.inv.indicator ha.compl
  have hbg : ∀ r, ‖g r‖ ≤ δ⁻¹ := by
    intro r
    by_cases hr : r ∈ Aᶜ
    · rw [show g r = (f r)⁻¹ from indicator_of_mem hr _,norm_inv]
      exact inv_anti₀ hd (le_of_not_gt hr)
    rw [show g r = 0 from indicator_of_notMem hr _,norm_zero]
    exact (inv_pos.mpr hd).le
  refine ⟨g,hg,hbg,fun v => ?_⟩
  have he : g * f = (fun _ => (1 : ℂ)) - A.indicator (fun _ => (1 : ℂ)) := by
    ext1 r
    by_cases hr : r ∈ A
    · simp [g,hr]
    have hne := norm_pos_iff.mp (lt_of_lt_of_le hd (le_of_not_gt (show ¬‖f r‖ < δ from hr)))
    simp [g,hr,hne]
  have hi := boundedIntegral_mul (resolution T sa) hg hf ⟨_,hbg⟩ hb
  have hk := boundedIntegral_sub (resolution T sa) (measurable_const (a := (1 : ℂ)))
    (measurable_const.indicator ha (f := fun _ => (1 : ℂ)))
    ⟨1,fun _ => by simp⟩ (by
      refine ⟨1,fun r => ?_⟩
      by_cases hr : r ∈ A <;> simp [hr])
  rw [boundedIntegral_const,boundedIntegral_indicator _ ha] at hk
  have conv : ∀ {p q : ℝ → ℂ} (hp : Measurable p) (hq : Measurable q)
      (bp : ∃ C : ℝ, ∀ t, ‖p t‖ ≤ C) (bq : ∃ C : ℝ, ∀ t, ‖q t‖ ≤ C), p = q →
        (resolution T sa).boundedIntegral p hp bp = (resolution T sa).boundedIntegral q hq bq :=
    by rintro p q hp hq bp bq rfl; rfl
  have heq := DFunLike.congr_fun (hi.symm.trans ((conv _ _ _ _ he).trans hk)) v
  change _ = (1 : ℂ) • v - event T sa A v at heq
  rw [one_smul] at heq
  exact heq

end QM.Spectral
