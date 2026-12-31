module

public import QM.ProductFormula.Strang
public import QM.ProductFormula.Trotter
public import QM.ProductFormula.Zeno
public import QM.Measurement
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detection errors in splitting and Zeno experiments

Test an arbitrary effect after an operator K of norm at most one. The result
includes the probability of successful postselection, so it is meaningful
also on a branch of probability zero. All bounds are uniform in the input
state and in the final detector.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Perturbation ProbabilisticTheory QuantumMechanics Filter ContinuousLinearMap
open scoped ComplexOrder Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contraction_le {K : H →L[ℂ] H} (hk : ‖K‖ ≤ 1) : star K * K ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
  exact (right_contraction hk _).trans ((norm_star _).le.trans hk)

variable (ω : (quantum H).State) (D : (quantum H).Effect)

/-- Initial effect for success of the branch K and a click of detector D. -/
def detected {K : H →L[ℂ] H} (hk : ‖K‖ ≤ 1) : (quantum H).Effect := by
  have h₀ : 0 ≤ (D : H →L[ℂ] H) := D.property.1
  have h₁ : (D : H →L[ℂ] H) ≤ 1 := D.property.2
  refine ⟨⟨star K * (D : H →L[ℂ] H) * K, IsSelfAdjoint.of_nonneg
    (star_left_conjugate_nonneg h₀ K)⟩, star_left_conjugate_nonneg h₀ K, ?_⟩
  have he := star_left_conjugate_le_conjugate h₁ K
  rw [mul_one] at he
  exact he.trans (contraction_le hk)

/-- Joint probability. There is no division by the survival probability. -/
def detection (K : H →L[ℂ] H) : ℝ := (ω.extend (star K * (D : H →L[ℂ] H) * K)).re

theorem detection_born {K : H →L[ℂ] H} (hk : ‖K‖ ≤ 1) :
    detection ω D K = Measurement.born ω (detected D hk) :=
  congrArg Complex.re (State.extend_apply ω (detected D hk))

theorem detection_probability {K : H →L[ℂ] H} (hk : ‖K‖ ≤ 1) :
    detection ω D K ∈ Set.Icc (0:ℝ) 1 := by
  rw [detection_born ω D hk]
  exact Measurement.born_mem _ _

private theorem state_upper (T : H →L[ℂ] H) (ht : IsSelfAdjoint T) :
    (ω.extend T).re ≤ ‖T‖ := by
  have hu := ω.extend.apply_le_of_isSelfAdjoint T ht
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, State.extend_one,
    smul_eq_mul, mul_one] at hu
  exact (Complex.le_def.mp hu).1

theorem born_lipschitz (E : (quantum H).Effect) :
    |Measurement.born ω D - Measurement.born ω E| ≤
      ‖(D : H →L[ℂ] H) - (E : H →L[ℂ] H)‖ := by
  have hu (P Q : (quantum H).Effect) :
      Measurement.born ω P - Measurement.born ω Q ≤
      ‖(P : H →L[ℂ] H) - (Q : H →L[ℂ] H)‖ := by
    have he := state_upper ω _ (P.val.property.sub Q.val.property)
    rw [map_sub, State.extend_apply, State.extend_apply, Complex.sub_re] at he
    exact he
  refine abs_le.mpr ⟨?_, hu D E⟩
  rw [norm_sub_rev, neg_le, neg_sub]
  exact hu E D

theorem detection_error {U V : H →L[ℂ] H} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    |detection ω D U - detection ω D V| ≤ 2 * ‖U - V‖ := by
  rw [detection_born ω D hu, detection_born ω D hv]
  refine (born_lipschitz ω _ _).trans ?_
  let E := (D : H →L[ℂ] H)
  have he : ‖E‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg E D.property.1).mpr D.property.2
  change ‖star U * E * U - star V * E * V‖ ≤ _
  rw [show star U * E * U - star V * E * V =
    star U * E * (U - V) + (star U - star V) * E * V by
      rw [mul_sub, sub_mul, sub_mul, sub_add_sub_cancel], two_mul]
  have hs : ‖star U * E‖ ≤ 1 :=
    (right_contraction he _).trans ((norm_star _).le.trans hu)
  refine (norm_add_le _ _).trans (add_le_add (left_contraction hs _) ?_)
  refine (right_contraction hv _).trans ((right_contraction he _).trans ?_)
  rw [← star_sub, norm_star]

/-- The event with no further test is K* K. -/
def success (K : H →L[ℂ] H) : ℝ := (ω.extend (star K * K)).re

theorem success_eq_detection (K : H →L[ℂ] H) :
    success ω K = detection ω (Effect.ofProjection (IsStarProjection.one (R := H →L[ℂ] H))) K := by
  rw [detection, Effect.coe_ofProjection, mul_one]
  rfl

/-- For a density operator, success is the trace of the unnormalized output. -/
theorem success_trace (ρ : DensityOperator H) (K : H →L[ℂ] H) :
    success ρ.toState K = ((K • ρ.val).mulRight (star K)).trace.re := by
  rw [success, DensityOperator.extend_toState, TraceClass.trace_mulRight,
    ← smul_smul, ← TraceClass.trace_mulRight]

theorem success_ket (K : H →L[ℂ] H) (hk : ‖K‖ ≤ 1) (x : H) (hx : ‖x‖ = 1) :
    success (Measurement.ketDensity x hx).toState K = ‖K x‖ ^ 2 := by
  rw [success_eq_detection, detection_born _ _ hk, Measurement.born_ketDensity]
  change (inner ℂ x ((star K * (1 : H →L[ℂ] H) * K) x)).re = _
  rw [mul_one, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

variable (h : Hbar) (A B P : H →L[ℂ] H)

theorem trotter_detection (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    |detection ω D (split h A B (t/n) ^ n) - detection ω D (evolve h (A+B) t)| ≤
      ‖A * B - B * A‖ / h.val ^ 2 * t ^ 2 / n := by
  refine (detection_error ω D (contraction_pow (split_contraction h A B ha hb _) _)
    (norm_evolve_le_one h _ (ha.add hb) _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (trotter_error h A B ha hb t hn)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem strang_detection (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    |detection ω D (strangStep h A B (t/n) ^ n) - detection ω D (evolve h (A+B) t)| ≤
    (‖bracket A (bracket A B)‖ + 2 * ‖bracket B (bracket B A)‖) * |t| ^ 3 /
      (12 * h.val ^ 3) / n ^ 2 := by
  refine (detection_error ω D (contraction_pow (strang_contraction h A B ha hb _) _)
    (norm_evolve_le_one h _ (ha.add hb) _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (strang_error h A B ha hb t hn)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem zeno_detection (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    |detection ω D (compress h A P (t/n) ^ n) - detection ω D (confined h A P t)| ≤
      (‖A * P - P * A‖ / h.val) ^ 2 * t ^ 2 / n := by
  refine (detection_error ω D (contraction_pow (compress_contraction h A P ha hp _) _)
    (confined_contraction h A P ha hp _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (zeno_error h A P ha hp t hn)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem success_confined (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) :
    success ω (confined h A P t) = Measurement.born ω (Effect.ofProjection hp) := by
  have hu := (unitary_evolve h _ (compressed_selfAdjoint A P ha hp) t).1
  rw [success, confined, star_mul, ← mul_assoc, mul_assoc (star P), hu, mul_one,
    hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  exact congrArg Complex.re (State.extend_apply ω (Effect.ofProjection hp))

/-- The loss compared with the initial probability of the subspace. -/
theorem zeno_loss (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    Measurement.born ω (Effect.ofProjection hp) - success ω (compress h A P (t/n) ^ n) ∈
      Set.Icc 0 ((‖A * P - P * A‖ / h.val) ^ 2 * t ^ 2 / n) := by
  constructor
  · let K := compress h A P (t/n) ^ n
    have he : K * P = K := by
      unfold K
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ, mul_assoc, compress, mul_assoc (P * _), hp.isIdempotentElem.eq]
    have hu : star K * K ≤ P := by
      have hi := star_left_conjugate_le_conjugate (contraction_le
        (contraction_pow (compress_contraction h A P ha hp (t/n)) n)) P
      change star P * (star K * K) * P ≤ star P * 1 * P at hi
      rw [← mul_assoc, ← star_mul, he, mul_assoc, he, mul_one, hp.isSelfAdjoint.star_eq,
        hp.isIdempotentElem.eq] at hi
      exact hi
    have hw : ω.extend P = (Measurement.born ω (Effect.ofProjection hp) : ℂ) :=
      State.extend_apply ω (Effect.ofProjection hp)
    have hl := OrderHomClass.mono ω.extend hu
    rw [hw] at hl
    exact sub_nonneg.mpr (Complex.le_def.mp hl).1
  · rw [← success_confined ω h A P ha hp t, success_eq_detection, success_eq_detection]
    exact (neg_le_abs _).trans (zeno_detection ω _ h A P ha hp t hn) |>.trans'
      (le_of_eq (neg_sub _ _).symm)

theorem zeno_state (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) :
    Tendsto (fun n : ℕ => success ω (compress h A P (t/n) ^ n)) atTop
      (𝓝 (Measurement.born ω (Effect.ofProjection hp))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (‖A * P - P * A‖ / h.val) ^ 2 * t ^ 2)).div_atTop
      tendsto_natCast_atTop_atTop) (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := zeno_loss ω h A P ha hp t hn
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg he.1]
  exact he.2

end QM.ProductFormula
