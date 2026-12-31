module

public import QM.Boson.Coherent
public import QM.Boson.Conservation
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Ring

/-!
# What a total-particle counter measures

The probability sums over the full degenerate eigenspace of total number.
For a multimode coherent vector the multinomial theorem resums those
weights into one Poisson law at the sum of the intensities.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem number_probability (x : Space ι) (k : ℕ) :
    Projective.weight (numberEvent ι {(k : ℝ)}) x =
      ∑ n ∈ Finset.univ.piAntidiag k, ‖x n‖ ^ 2 := by
  let y := numberEvent ι {(k : ℝ)} x
  have he (n : Occupation ι) : y n = if grade n = k then x n else 0 := by
    simp only [y, numberEvent_apply (measurableSet_singleton _), Set.mem_singleton_iff,
      Nat.cast_inj]
  have hz (n : Occupation ι) (h : n ∉ Finset.univ.piAntidiag k) : ‖y n‖ ^ 2 = 0 := by
    have hg : grade n ≠ k := fun heq => h (Finset.mem_piAntidiag.mpr
      ⟨heq, fun i _ => Finset.mem_univ i⟩)
    rw [he, ite_eq_right hg, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  refine ((norm_sq_hasSum y).unique (hasSum_sum_of_ne_finset_zero hz)).trans ?_
  refine Finset.sum_congr rfl fun n hn => ?_
  have hg : grade n = k := (Finset.mem_piAntidiag.mp hn).1
  rw [he, ite_eq_left hg]

def totalIntensity (α : ι → ℂ) : ℝ := ∑ i, Coherent.intensity (α i)

theorem coherent_weight_multinomial (α : ι → ℂ) (n : Occupation ι) :
    ‖coherent α n‖ ^ 2 = Real.exp (-totalIntensity α) *
      (Nat.multinomial Finset.univ n * (∏ i, Coherent.intensity (α i) ^ n i) /
        (grade n).factorial) := by
  rw [coherent_poisson]
  simp only [Coherent.poisson, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    totalIntensity, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply congrArg ((∏ i, Real.exp (-Coherent.intensity (α i))) * ·)
  have hp : (∏ i, ((n i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [div_eq_div_iff hp (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
  have hm : (∏ i, ((n i).factorial : ℝ)) * (Nat.multinomial Finset.univ n : ℝ) =
      ((grade n).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ n
  rw [← hm]
  ring

/-- Total counting statistics include the degenerate sectors, even for
the vacuum or an empty mode set. -/
theorem coherent_total_poisson (α : ι → ℂ) (k : ℕ) :
    Projective.weight (numberEvent ι {(k : ℝ)}) (coherent α) =
      Real.exp (-totalIntensity α) * (totalIntensity α ^ k / k.factorial) := by
  rw [number_probability, totalIntensity, Finset.sum_pow_eq_sum_piAntidiag,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have h : grade n = k := (Finset.mem_piAntidiag.mp hn).1
  rw [coherent_weight_multinomial, h, totalIntensity]

/-- Any number-conserving one-body lift preserves the input Poisson count law. -/
theorem evolved_coherent_total_poisson {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (h : Hbar) (t : ℝ) (α : ι → ℂ) (k : ℕ) :
    Projective.weight (numberEvent ι {(k : ℝ)})
      (Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (coherent α)) =
      Real.exp (-totalIntensity α) * (totalIntensity α ^ k / k.factorial) := by
  rw [dGamma_sector_probability hA, coherent_total_poisson]

end QM.Boson
end
