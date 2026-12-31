module

public import QM.Rutherford.Regularization

/-!
# An ordinary family of integrals approaching the singular Coulomb law
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open Complex MeasureTheory Filter
open scoped Topology

theorem kernel_integrable {s : ℂ} (hs : 0 < s.re) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1)) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_cpow'
  simp only [sub_re,one_re]
  linarith

theorem kernel_integral {s : ℂ} (hs : 0 < s.re) :
    s * (∫ u : ℝ in 0..1, (u : ℂ) ^ (s-1)) = 1 := by
  have hne : s ≠ 0 := fun hz => hs.ne' (by rw [hz,zero_re])
  have hr : -1 < (s-1).re := by rw [sub_re,one_re]; linarith
  rw [integral_cpow (Or.inl hr),sub_add_cancel,ofReal_one,ofReal_zero,one_cpow,zero_cpow hne,
    sub_zero,mul_div_cancel₀ _ hne]

theorem angular_integrable {s : ℂ} (hs : 0 < s.re) (l : ℕ) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s-1) * angular l u) volume 0 1 := by
  have ht := (subtracted_integrable hs.le l).add (kernel_integrable hs)
  simpa only [angular_forward,mul_sub,mul_one,sub_add_cancel] using ht

/-- Away from the boundary, no subtraction is needed. -/
theorem ordinary_moment {s : ℂ} (hs : 0 < s.re) (l : ℕ) :
    s * (∫ u : ℝ in 0..1, (u : ℂ) ^ (s-1) * angular l u) = moment s l := by
  rw [← finitePart_angular hs.le,finitePart,angular_forward]
  simp only [mul_sub,mul_one]
  rw [intervalIntegral.integral_sub (angular_integrable hs l) (kernel_integrable hs),
    mul_sub,kernel_integral hs,add_sub_cancel]

theorem weight_continuousAt {s : ℂ} (hs : 0 ≤ s.re) (k : ℕ) :
    ContinuousAt (fun z => weight z k) s := by
  by_cases h : k = 0
  · simp [h,continuousAt_const]
  simp only [weight,h,↓reduceIte]
  exact continuousAt_id.div (continuousAt_id.add continuousAt_const) (shifted_ne hs h)

theorem moment_continuousAt {s : ℂ} (hs : 0 ≤ s.re) (l : ℕ) :
    ContinuousAt (fun z => moment z l) s := by
  exact tendsto_finsetSum (Finset.range (l+1)) (f := fun k z => coefficient l k * weight z k)
    fun k _ => (weight_continuousAt hs k).tendsto.const_mul _

/-- Approach from Re s > 0. No integration of u^(−1−iη) against a
constant at the endpoint is being assumed. -/
theorem moment_boundary (η : ℝ) (l : ℕ) :
    Tendsto (fun ε : ℝ =>
      let s := (ε : ℂ) - I * η
      partialS η 0 * (s * (∫ u : ℝ in 0..1, (u : ℂ)^(s-1) * angular l u)))
      (𝓝[>] 0) (𝓝 (partialS η l)) := by
  have ht : Tendsto (fun ε : ℝ => (ε : ℂ) - I * η) (𝓝[>] 0) (𝓝 (-I * η)) := by
    have h : Continuous (fun ε : ℝ => (ε : ℂ) - I * η) := by fun_prop
    simpa only [ofReal_zero,zero_sub,neg_mul] using (h.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hm := ((moment_continuousAt (s := -I * η) (by simp) l).tendsto.comp ht).const_mul
    (partialS η 0)
  rw [phase_moment] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hh : 0 < ((ε : ℂ) - I * η).re := by simpa using (show 0 < ε from he)
  exact congrArg (partialS η 0 * ·) (ordinary_moment hh l).symm

end QM.Rutherford
