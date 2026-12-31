module

public import QM.Hubbard.Analyzer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability of a two-site CHSH score under state and detector errors -/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def correlation (p q : ι) (v : State ι) (a c : Bell.Setting) : ℝ :=
  Bell.productAverage (fun s u => Projective.weight (spinCoincidence p q a c s u) v)

def score (p q : ι) (v : State ι) (A B : Bool → Bell.Setting) : ℝ :=
  Bell.chsh (fun i j => correlation p q v (A i) (B j))

theorem correlation_inner {p q : ι} (hpq : p ≠ q) (v : State ι) (a c : Bell.Setting) :
    correlation p q v a c = (⟪analyzer p a v, analyzer q c v⟫_ℂ).re := by
  have h := ContinuousLinearMap.adjoint_inner_right (analyzer p a) v (analyzer q c v)
  rw [← ContinuousLinearMap.star_eq_adjoint, (analyzer_dichotomic p a).1.star_eq,
    ← mul_apply_eq_comp] at h
  rw [h.symm, analyzer, analyzer, sub_mul, mul_sub, mul_sub]
  have hprob (s u : Bool) : ⟪v,(spinEvent p a s * spinEvent q c u) v⟫_ℂ =
      (Projective.weight (spinCoincidence p q a c s u) v : ℂ) :=
    Projective.expectation (spinCoincidence_projection hpq a c s u) v
  simp only [sub_apply, inner_sub_right, hprob,
    Complex.sub_re, Complex.ofReal_re, correlation, Bell.productAverage]
  ring

theorem analyzer_error (p : ι) (v w : State ι) (hw : ‖w‖ = 1) (a c : Bell.Setting) :
    ‖analyzer p a v - analyzer p c w‖ ≤ ‖v-w‖ + chord a c := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (analyzer p a w) _).trans ?_
  rw [← map_sub, Bell.dichotomic_norm (analyzer_dichotomic p a), ← sub_apply]
  refine add_le_add le_rfl (((analyzer p a - analyzer p c).le_opNorm w).trans ?_)
  rw [hw, mul_one]
  exact analyzer_distance _ _ _

theorem correlation_error {p q : ι} (hpq : p ≠ q) (v w : State ι) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (a c a' c' : Bell.Setting) :
    |correlation p q v a c - correlation p q w a' c'| ≤
      2*‖v-w‖ + chord a a' + chord c c' := by
  rw [correlation_inner hpq, correlation_inner hpq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪analyzer p a' w, analyzer q c v⟫_ℂ _).trans ?_
  rw [← inner_sub_left, ← inner_sub_right]
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  rw [Bell.dichotomic_norm (analyzer_dichotomic p a'),
    Bell.dichotomic_norm (analyzer_dichotomic q c), hv, hw, mul_one, one_mul]
  linarith [analyzer_error p v w hw a a', analyzer_error q v w hw c c']

theorem score_error {p q : ι} (hpq : p ≠ q) (v w : State ι) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (A B A' B' : Bool → Bell.Setting) :
    |score p q v A B - score p q w A' B'| ≤
      8*‖v-w‖ + 2 * (∑ i, (chord (A i) (A' i) + chord (B i) (B' i))) := by
  have h (i j : Bool) := abs_le.mp (correlation_error hpq v w hv hw (A i) (B j) (A' i) (B' j))
  rw [score, score, Bell.chsh, Bell.chsh, Fintype.sum_bool]
  rw [abs_le]
  constructor <;> linarith only [h false false, h true false, h false true, h true true]

end QM.Hubbard
end
