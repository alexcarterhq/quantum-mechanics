module

public import QM.Rutherford.Legendre
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness from all angular power moments
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory Filter Polynomial
open scoped Topology
local notation "μ" => (volume.restrict (Set.Ioc (0 : ℝ) 1))

variable {g : ℝ → ℂ} (h : Integrable g μ)

include h in
theorem power_integrable (m : ℕ) :
    Integrable (fun u : ℝ => (u : ℂ)^m * g u) μ := by
  apply h.bdd_mul (c := 1) (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1]
  exact pow_le_one₀ hu.1.le hu.2

include h in
theorem test_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun u => f u • g u) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn f (Set.Icc 0 1))
  exact h.bdd_smul C hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hC u ⟨hu.1.le,hu.2⟩)

variable (hz : ∀ n : ℕ, (∫ u, (u : ℂ)^n * g u ∂μ) = 0)
include h hz

theorem polynomial_zero (p : ℝ[X]) :
    (∫ u, p.eval u • g u ∂μ) = 0 := by
  have hp (u : ℝ) : p.eval u • g u =
      ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : ℂ) * ((u : ℂ)^i * g u) := by
    rw [eval_eq_sum_range,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
  simp_rw [hp]
  rw [integral_finsetSum _ (f := fun i (u : ℝ) => (p.coeff i : ℂ) * ((u : ℂ)^i * g u))
    (fun i _ => (power_integrable h i).const_mul _)]
  simp only [integral_const_mul,hz,mul_zero,Finset.sum_const_zero]

theorem continuous_test_zero {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u, f u • g u ∂μ) = 0 := by
  apply norm_le_zero_iff.mp
  have ht := (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (∫ u, ‖g u‖ ∂μ)
  rw [zero_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
  rw [← sub_zero (∫ u, f u • g u ∂μ),← polynomial_zero h hz p,
    ← integral_sub (test_integrable h hf) (test_integrable h p.continuous)]
  change _ ≤ ε * _
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (h.norm.const_mul ε)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hp u ⟨hu.1.le,hu.2⟩).le (norm_nonneg _)

theorem power_moment_unique : ∀ᵐ u ∂μ, g u = 0 := by
  exact ae_eq_zero_of_integral_contDiff_smul_eq_zero h.locallyIntegrable
    (fun _ hf _ => continuous_test_zero h hz hf.continuous)

end QM.Rutherford
