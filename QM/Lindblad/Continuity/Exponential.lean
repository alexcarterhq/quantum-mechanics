module

public import QM.Lindblad.Continuity.Local

/-!
# Every right-continuous semigroup in a Banach algebra is exponential

Approximate a desired positive time from above by integer multiples of
the small times from the logarithm argument. The one-sided continuity
at zero suffices to pass to the limit.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter Set
open scoped Topology

namespace Continuity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem round_up {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    {t : ℝ} (hs : 0 ≤ t) :
    ∃ k : ℕ → ℕ, (∀ n, t ≤ (k n : ℝ) * u n) ∧
      Tendsto (fun n => (k n : ℝ) * u n - t) atTop (𝓝[≥] 0) := by
  let k := fun n => ⌈t / u n⌉₊
  have h₁ (n : ℕ) : t ≤ (k n : ℝ) * u n := (div_le_iff₀ (hu n)).mp (Nat.le_ceil _)
  have h₂ (n : ℕ) : (k n : ℝ) * u n - t ≤ u n := by
    have hk : (k n : ℝ) < t / u n + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hs (hu n).le)
    have he := mul_lt_mul_of_pos_right hk (hu n)
    rw [add_mul, div_mul_cancel₀ _ (hu n).ne', one_mul, add_comm] at he
    exact sub_le_iff_le_add.mpr he.le
  exact ⟨k, h₁, tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun n => sub_nonneg.mpr (h₁ n)) h₂ ht,
      Eventually.of_forall (fun n => sub_nonneg.mpr (h₁ n))⟩⟩

theorem integer_multiple {F : ℝ → A} (h₀ : F 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t) = F s * F t)
    {s : ℝ} (hs : 0 ≤ s) {D : A} (he : F s = exp (s • D)) (k : ℕ) :
    F (k*s) = exp ((k*s) • D) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  have hp : F (k*s) = (F s)^k := by
    induction k with
    | zero => simp [h₀]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (mul_nonneg (Nat.cast_nonneg _) hs) hs,
        ih, pow_succ]
  rw [hp, he, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem exponential {F : ℝ → A} (h₀ : F 0 = 1)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t) = F s * F t)
    (hf : Tendsto F (𝓝[≥] 0) (𝓝 1)) :
    ∃ D : A, ∀ t : ℝ, 0 ≤ t → F t = exp (t • D) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  obtain ⟨D,u,hu,ht,he⟩ := small_times hf hadd
  refine ⟨D, fun t hs => ?_⟩
  obtain ⟨k,hk,hk'⟩ := round_up hu ht hs
  have h₁ : Tendsto (fun n => F ((k n : ℝ) * u n)) atTop (𝓝 (F t)) := by
    have hlim := (hf.comp hk').mul_const (F t)
    rw [one_mul] at hlim
    refine hlim.congr (fun n => ?_)
    rw [Function.comp_apply, ← hadd _ _ (sub_nonneg.mpr (hk n)) hs, sub_add_cancel]
  have h₂ : Tendsto (fun n => (k n : ℝ) * u n) atTop (𝓝 t) := by
    have hlim := (tendsto_nhdsWithin_iff.mp hk').1.add_const t
    simpa only [sub_add_cancel, zero_add] using hlim
  refine tendsto_nhds_unique h₁ ((h₂.smul_const D).exp.congr fun n => ?_)
  exact (integer_multiple h₀ hadd (hu n).le (he n) (k n)).symm

end Continuity

end QM.Lindblad
end
