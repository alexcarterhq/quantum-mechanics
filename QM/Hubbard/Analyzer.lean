module

public import QM.Hubbard.LocalMeasurement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spin analyzer observables and directional error

The chordal distance between analyzing directions controls the change
of the dichotomic observable on the whole Fock space.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

section Bounds

variable {M : Type*} [Fintype M] {A P : Op M} {d : ℝ}

theorem square_weight (ha : IsSelfAdjoint A) (hp : IsStarProjection P)
    (he : A * A = (d : ℂ)^2 • P) (v : Space M) :
    ‖A v‖ ^ 2 = d^2 * Projective.weight P v := by
  apply Complex.ofReal_injective
  have h := ContinuousLinearMap.adjoint_inner_right A v (A v)
  rw [← ContinuousLinearMap.star_eq_adjoint, ha.star_eq, ← mul_apply_eq_comp, he,
    smul_apply, inner_smul_right, Projective.expectation hp, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal] at h
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  exact h.symm

theorem square_norm_bound (ha : IsSelfAdjoint A) (hp : IsStarProjection P)
    (hd : 0 ≤ d) (he : A * A = (d : ℂ)^2 • P) :
    ‖A‖ ≤ d := by
  refine ContinuousLinearMap.opNorm_le_bound _ hd ?_
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [square_weight ha hp he, mul_pow]
  exact mul_le_mul_of_nonneg_left (Projective.weight_le hp v) (sq_nonneg _)

theorem square_projection_norm (ha : IsSelfAdjoint A) (hp : IsStarProjection (A*A)) :
    ‖A‖ ≤ 1 := square_norm_bound ha hp zero_le_one (by simp)

theorem projection_norm (hp : IsStarProjection P) :
    ‖P‖ ≤ 1 := square_projection_norm hp.isSelfAdjoint (by rw [hp.isIdempotentElem.eq]; exact hp)

end Bounds

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def analyzer (p : ι) (a : Bell.Setting) : Observable ι :=
  spinEvent p a true - spinEvent p a false

theorem analyzer_dichotomic (p : ι) (a : Bell.Setting) :
    Bell.IsDichotomic (analyzer p a) := by
  have hp := localSpin_projection p (Bell.event_projection a true)
  let P := localSpin p (Bell.event a true)
  change Bell.IsDichotomic (P - (1 - P))
  constructor
  · exact hp.isSelfAdjoint.sub hp.one_sub.isSelfAdjoint
  rw [sub_mul, mul_sub P P (1-P), mul_sub (1-P) P (1-P)]
  unfold P
  rw [hp.isIdempotentElem.eq, hp.one_sub.isIdempotentElem.eq, hp.one_sub_mul_self,
    hp.mul_one_sub_self]
  abel

theorem analyzer_formula (p : ι) (a : Bell.Setting) :
    analyzer p a = localSpin p (Bell.observable a) - (1 - localSpin p 1) := by
  have he : Bell.event a true - Bell.event a false = Bell.observable a := by
    apply Matrix.ext
    intro i j
    simp [Bell.event, Bell.sign]
    ring
  rw [analyzer, spinEvent_true, spinEvent_false, onsite, ← he, map_sub]
  abel

theorem analyzer_sub (p : ι) (a c : Bell.Setting) :
    analyzer p a - analyzer p c = localSpin p (Bell.observable a - Bell.observable c) := by
  rw [analyzer_formula, analyzer_formula, map_sub]
  abel

def chord (a c : Bell.Setting) : ℝ :=
  Real.sqrt ((a.x-c.x)^2 + (a.z-c.z)^2)

theorem chord_nonneg (a c : Bell.Setting) : 0 ≤ chord a c := Real.sqrt_nonneg _

theorem chord_sq (a c : Bell.Setting) :
    chord a c ^ 2 = (a.x-c.x)^2 + (a.z-c.z)^2 := Real.sq_sqrt (by positivity)

theorem analyzer_sub_square (p : ι) (a c : Bell.Setting) :
    (analyzer p a - analyzer p c) * (analyzer p a - analyzer p c) =
      (chord a c : ℂ)^2 • localSpin p 1 := by
  rw [analyzer_sub, localSpin_mul, ← map_smul]
  apply congrArg (localSpin p)
  rw [← Complex.ofReal_pow, chord_sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Bell.observable, Matrix.mul_apply] <;> ring

theorem analyzer_distance (p : ι) (a c : Bell.Setting) :
    ‖analyzer p a - analyzer p c‖ ≤ chord a c := by
  refine square_norm_bound ?_ ?_ (chord_nonneg a c) (analyzer_sub_square p a c)
  · rw [isSelfAdjoint_iff, adjoint_sub, (analyzer_dichotomic p a).1.star_eq,
      (analyzer_dichotomic p c).1.star_eq]
  exact localSpin_projection p (by simp [isStarProjection_iff'])

end QM.Hubbard
end
