module

public import QM.Ensemble.Distance
import Mathlib.Tactic.Ring

/-!
# Distinguishing a preparation from a single occupied mode
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (p : ι → ℝ)

/-- A test for a single mode attains half of the trace-norm difference. -/
theorem distance_to_mode (hp : HasSum p 1) (hn : ∀ j, 0 ≤ p j) (i : ι) :
    ‖mixture b p - rankOne (b i) (b i)‖ = 2 * (1 - p i) := by
  classical
  let q := fun j => if j = i then (1:ℝ) else 0
  have hq : HasSum q 1 := (hasSum_ite_eq i (1:ℝ)).congr_fun fun j => by
    simp [q,eq_comm]
  have hk (j : ι) : 0 ≤ q j := by simp [q]; split <;> simp
  have hm : mixture b q = rankOne (b i) (b i) := by
    refine (mixture_hasSum _ _ b.orthonormal.norm_eq_one hq.summable).unique
      ((hasSum_ite_eq i (rankOne (b i) (b i))).congr_fun fun j => ?_)
    by_cases hj : j = i <;> simp [q,hj,Ne.symm,eq_comm]
  have hi : p i ≤ 1 := hp.tsum_eq ▸ hp.summable.le_tsum i (fun j _ => hn j)
  rw [← hm,diagonal_distance b p q hp.summable hq.summable hn hk]
  have h := hp.add (hasSum_ite_eq i (1 - 2 * p i))
  rw [show (1:ℝ) + (1 - 2 * p i) = 2 * (1 - p i) by ring] at h
  refine HasSum.tsum_eq (h.congr_fun fun j => ?_)
  by_cases hj : j = i
  · subst j
    simp only [q,ite_true,abs_of_nonpos (sub_nonpos.mpr hi)]
    ring
  simp [q,hj,abs_of_nonneg (hn j)]

end QM.Ensemble
