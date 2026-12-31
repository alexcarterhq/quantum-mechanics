module

public import QM.Lindblad.Product
import Mathlib.Tactic.Ring

/-!
# A local logarithm determines a continuous semigroup on dyadic times

Only the right limit at zero and the forward composition law enter.
All arguments here are in a general real unital Banach algebra.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter Set
open scoped Topology

namespace Continuity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem local_doubling {F : ℝ → A} (hf : Tendsto F (𝓝[≥] 0) (𝓝 1))
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t) = F s * F t) :
    ∃ (L : A → A) (r : ℝ), 0 < r ∧ ∀ s ∈ Icc 0 r,
      exp (L (F s)) = F s ∧ L (F (s+s)) = (2 : ℝ) • L (F s) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  let I := ContinuousLinearEquiv.refl ℝ A
  have he : HasStrictFDerivAt exp (I : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp I 0
  have hl : Tendsto L (𝓝 1) (𝓝 0) := by
    have hL := he.to_localInverse.hasFDerivAt.continuousAt.tendsto
    rw [he.localInverse_apply_image, exp_zero] at hL
    exact hL
  have ht : Tendsto (fun s => (2 : ℝ) • L (F s)) (𝓝[≥] 0) (𝓝 0) := by
    simpa only [smul_zero, Function.comp_def] using (hl.comp hf).const_smul (2:ℝ)
  have hs : ∀ᶠ s in 𝓝[≥] (0:ℝ),
      exp (L (F s)) = F s ∧ L (F (s+s)) = (2 : ℝ) • L (F s) := by
    have hr : ∀ᶠ x in 𝓝 (1:A), exp (L x) = x := by
      rw [← exp_zero]
      exact he.eventually_right_inverse
    filter_upwards [hf.eventually hr, ht.eventually he.eventually_left_inverse,
      self_mem_nhdsWithin] with s h₁ h₂ sp
    refine ⟨h₁, ?_⟩
    have hs : 0 ≤ s := sp
    have hpow : exp ((2 : ℝ) • L (F s)) = F (s+s) := by
      rw [two_smul, exp_add_of_commute (Commute.refl _), h₁, hadd s s hs hs]
    change L (exp ((2 : ℝ) • L (F s))) = _ at h₂
    rwa [hpow] at h₂
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hs
  have hu₀ : 0 < u := hu
  exact ⟨L, u/2, half_pos hu₀, fun _ h => hu' ⟨h.1, h.2.trans_lt (half_lt_self hu₀)⟩⟩

theorem small_times {F : ℝ → A} (hf : Tendsto F (𝓝[≥] 0) (𝓝 1))
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t) = F s * F t) :
    ∃ (D : A) (u : ℕ → ℝ), (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ n, F (u n) = exp (u n • D) := by
  obtain ⟨L,r,hr,hl⟩ := local_doubling hf hadd
  let u := fun n : ℕ => r / 2 ^ n
  let D := r⁻¹ • L (F r)
  have hu (n : ℕ) : 0 < u n := div_pos hr (pow_pos zero_lt_two n)
  have hr' (n : ℕ) : u n ∈ Icc 0 r := by
    exact ⟨(hu n).le, div_le_self hr.le (one_le_pow₀ one_le_two)⟩
  have hu' : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have he (n : ℕ) : L (F (u n)) = u n • D := by
    induction n with
    | zero => simp [D, u, smul_smul, hr.ne']
    | succ n ih =>
      have hsum : u (n+1) + u (n+1) = u n := by
        simp only [u, pow_succ, div_mul_eq_div_div]
        ring
      apply (smul_right_inj (two_ne_zero : (2:ℝ) ≠ 0)).mp
      rw [← (hl _ (hr' (n+1))).2, hsum, ih, two_smul, ← add_smul, hsum]
  exact ⟨D, u, hu, hu', fun n => by rw [← he, (hl _ (hr' n)).1]⟩

end Continuity

end QM.Lindblad
end
