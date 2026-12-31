module

public import QM.Rutherford.MomentDensity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of a forward-subtracted kernel from the partial waves
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory Filter Finset
local notation "μ" => (volume.restrict (Set.Ioc (0 : ℝ) 1))

/-- Multiplication by u removes the first-order forward singularity. -/
def weighted (g : ℝ → ℂ) (u : ℝ) : ℂ := (u : ℂ) * g u

def subtest (g : ℝ → ℂ) (l : ℕ) (u : ℝ) : ℂ := g u * (angular l u - 1)

theorem subtest_expansion (g : ℝ → ℂ) (l : ℕ) (u : ℝ) :
    subtest g l u = ∑ k ∈ range l, coefficient l (k+1) * ((u : ℂ)^k * weighted g u) := by
  rw [subtest,angular_eq,sum_range_succ',coefficient_zero,pow_zero,one_mul,
    add_sub_cancel_right,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [weighted,pow_succ]
  ring

theorem coefficient_diag (n : ℕ) : coefficient n n ≠ 0 := by
  rw [coefficient_eq,Nat.choose_self,Nat.cast_one,mul_one]
  exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n n)).ne')

variable {g : ℝ → ℂ} (h : Integrable (weighted g) μ)
include h

theorem subtest_integrable (l : ℕ) : Integrable (subtest g l) μ := by
  rw [funext (subtest_expansion g l)]
  exact integrable_finsetSum _ (fun i _ => (power_integrable h i).const_mul _)

theorem subtest_integral (l : ℕ) :
    (∫ u, subtest g l u ∂μ) = ∑ k ∈ range l,
      coefficient l (k+1) * (∫ u : ℝ, (u : ℂ)^k * weighted g u ∂μ) := by
  simp_rw [subtest_expansion]
  rw [integral_finsetSum _ (f := fun i (u : ℝ) => coefficient l (i+1) *
    ((u : ℂ)^i * weighted g u)) (fun i _ => (power_integrable h i).const_mul _)]
  simp_rw [integral_const_mul]

theorem subtest_complete (hz : ∀ l : ℕ, (∫ u, subtest g l u ∂μ) = 0) : g =ᵐ[μ] 0 := by
  have hm (n : ℕ) : (∫ u : ℝ, (u : ℂ)^n * weighted g u ∂μ) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have e := hz (n+1)
      rw [subtest_integral h,sum_range_succ] at e
      have he : ∑ k ∈ range n, coefficient (n+1) (k+1) *
          (∫ u : ℝ, (u : ℂ)^k * weighted g u ∂μ) = 0 :=
        sum_eq_zero fun k hk => by rw [ih k (mem_range.mp hk),mul_zero]
      rw [he,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (coefficient_diag _)
  filter_upwards [power_moment_unique h hm,ae_restrict_mem measurableSet_Ioc] with u he hu
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hu.1.ne')

/-- If two kernels give the same moments with an unspecified forward
constant, both constants agree and the kernels coincide almost everywhere. -/
theorem subtracted_unique {f : ℝ → ℂ} (hf : Integrable (weighted f) μ)
    {a b : ℂ} (he : ∀ l, a + (∫ u, subtest g l u ∂μ) =
      b + (∫ u, subtest f l u ∂μ)) : a = b ∧ g =ᵐ[μ] f := by
  have hab := he 0
  simp only [subtest_integral h,subtest_integral hf,range_zero,sum_empty,add_zero] at hab
  have hd : Integrable (weighted (g-f)) μ := by
    have heq : weighted (g-f) = weighted g - weighted f := by
      ext u
      simp only [weighted,Pi.sub_apply,mul_sub]
    rw [heq]
    exact h.sub hf
  have hz : g - f =ᵐ[μ] 0 := by
    apply subtest_complete hd
    intro l
    have hs : subtest (g-f) l = fun u => subtest g l u - subtest f l u := by
      ext u
      simp only [subtest,Pi.sub_apply,sub_mul]
    rw [hs,integral_sub (subtest_integrable h l) (subtest_integrable hf l)]
    have hx := he l
    rw [hab] at hx
    exact sub_eq_zero.mpr (add_left_cancel hx)
  exact ⟨hab,hz.mono fun _ e => sub_eq_zero.mp e⟩

end QM.Rutherford
