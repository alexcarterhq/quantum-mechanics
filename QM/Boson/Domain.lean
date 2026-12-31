module

public import QM.Boson.Ladder
import Mathlib.Tactic.Linarith

/-!
# Ladder domains, number moments and unboundedness

The finite first number moment for a mode characterizes both of its
ladder domains. The norm identities and absence of a norm bound follow
from exact convergent sums and arbitrarily high number states.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem zero_off_range (i : ι) (x : Space ι) :
    ∀ n ∉ Set.range (up i), (n i : ℝ) * ‖x n‖ ^ 2 = 0 := by
  intro n hn
  have h : n i = 0 := by simpa only [up_mem_range, ne_eq, not_not] using hn
  rw [h, Nat.cast_zero, zero_mul]

private theorem ann_row_off_range (i : ι) (x : Space ι) :
    ∀ n ∉ Set.range (up i), ‖row (ann i) x n‖ ^ 2 = 0 := by
  intro n hn
  have h : n i = 0 := by simpa only [up_mem_range, ne_eq, not_not] using hn
  rw [ann_row, h, root_zero, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem annihilation_domain_iff (i : ι) (x : Space ι) :
    x ∈ (annihilation i).domain ↔ Summable (fun n => (n i : ℝ) * ‖x n‖ ^ 2) := by
  rw [annihilation, maximal_domain_iff, mem_two_iff,
    ← (up_injective i).summable_iff (zero_off_range i x)]
  simp only [cre_row, norm_mul, mul_pow, root_norm_sq, Function.comp_def, up_self]

theorem creation_domain_succ (i : ι) (x : Space ι) :
    x ∈ (creation i).domain ↔ Summable (fun n => ((n i : ℝ) + 1) * ‖x n‖ ^ 2) := by
  rw [creation, maximal_domain_iff, mem_two_iff,
    ← (up_injective i).summable_iff (ann_row_off_range i x)]
  simp only [Function.comp_def, ann_row, norm_mul, mul_pow, root_norm_sq,
    down_up, up_self, Nat.cast_succ]

theorem creation_domain_iff (i : ι) (x : Space ι) :
    x ∈ (creation i).domain ↔ Summable (fun n => (n i : ℝ) * ‖x n‖ ^ 2) := by
  rw [creation_domain_succ]
  simp only [add_mul, one_mul]
  constructor
  · intro hs
    simpa only [add_sub_cancel_right] using hs.sub (norm_sq_hasSum x).summable
  exact fun hs => hs.add (norm_sq_hasSum x).summable

theorem same_domain (i : ι) : (creation i).domain = (annihilation i).domain := by
  ext x
  rw [annihilation_domain_iff, creation_domain_iff]

/-- The squared annihilation norm is the occupation first moment. -/
theorem annihilation_norm_hasSum (i : ι) (x : (annihilation i).domain) :
    HasSum (fun n => (n i : ℝ) * ‖x.val n‖ ^ 2) (‖annihilation i x‖ ^ 2) := by
  rw [← (up_injective i).hasSum_iff (zero_off_range i x.val)]
  simpa only [Function.comp_def, up_self, annihilation_apply, norm_mul, mul_pow,
    root_norm_sq] using norm_sq_hasSum (annihilation i x)

theorem creation_norm_hasSum (i : ι) (x : (creation i).domain) :
    HasSum (fun n => ((n i : ℝ) + 1) * ‖x.val n‖ ^ 2) (‖creation i x‖ ^ 2) := by
  have h := norm_sq_hasSum (creation i x)
  have he : (fun n => ‖creation i x n‖ ^ 2) = (fun n => ‖row (ann i) x.val n‖ ^ 2) :=
    funext fun n => congrArg (fun z : ℂ => ‖z‖ ^ 2) (maximal_apply (ann i) x n)
  rw [he, ← (up_injective i).hasSum_iff (ann_row_off_range i x.val)] at h
  simpa only [Function.comp_def, ann_row, norm_mul, mul_pow, root_norm_sq,
    down_up, up_self, Nat.cast_succ] using h

/-- On the shared domain the quadratic form of the mixed commutator
equals the squared Hilbert norm. Neither operator product is required. -/
theorem creation_norm_sq (i : ι) (x : (creation i).domain) :
    ‖creation i x‖ ^ 2 =
      ‖annihilation i (Submodule.inclusion (same_domain i).le x)‖ ^ 2 + ‖x.val‖ ^ 2 := by
  apply (creation_norm_hasSum i x).unique
  simp only [add_mul, one_mul]
  exact (annihilation_norm_hasSum i (Submodule.inclusion (same_domain i).le x)).add
    (norm_sq_hasSum x.val)

theorem creation_injective (i : ι) : Function.Injective (creation i) := by
  intro x y h
  apply Subtype.ext
  apply lp.ext
  funext n
  have he := congrArg (fun v : Space ι => v (up i n)) h
  change creation i x (up i n) = creation i y (up i n) at he
  rw [creation_apply, creation_apply, up_self, down_up, root_succ] at he
  exact mul_left_cancel₀ (Coherent.step_ne_zero _) he

theorem ann_e_norm_sq (i : ι) (n : Occupation ι) :
    ‖(ann i (e n) : Space ι)‖ ^ 2 = (n i : ℝ) := by
  rw [ann_e, Submodule.coe_smul, coe_e, norm_smul, norm_ket, mul_one, root_norm_sq]

theorem cre_e_norm_sq (i : ι) (n : Occupation ι) :
    ‖(cre i (e n) : Space ι)‖ ^ 2 = (n i : ℝ) + 1 := by
  rw [cre_e, Submodule.coe_smul, coe_e, norm_smul, norm_ket, mul_one, root_norm_sq,
    Nat.cast_succ]

/-- Both ladders are genuinely unbounded, witnessed by the same number states. -/
theorem ladders_unbounded (i : ι) (C : ℝ) :
    ∃ x : Space ι, ∃ (ha : x ∈ (annihilation i).domain) (hc : x ∈ (creation i).domain),
      ‖x‖ = 1 ∧ C < ‖annihilation i ⟨x, ha⟩‖ ∧ C < ‖creation i ⟨x, hc⟩‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2)
  let n : Occupation ι := Pi.single i k
  have he : n i = k := Pi.single_eq_same _ _
  refine ⟨(e n).val, core_le_annihilation i (e n).property, core_le_creation i (e n).property,
    by rw [coe_e, norm_ket], ?_⟩
  rw [annihilation_core, creation_core]
  have ha := ann_e_norm_sq i n
  have hc := cre_e_norm_sq i n
  rw [he] at ha hc
  constructor
  · nlinarith [norm_nonneg (ann i (e n) : Space ι)]
  · nlinarith [norm_nonneg (cre i (e n) : Space ι)]

end QM.Boson
end
