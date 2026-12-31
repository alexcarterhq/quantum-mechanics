module

public import QM.ProductFormula.Estimate
public import QM.Projection
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Zeno product formula for an arbitrary orthogonal projection

The effective Hamiltonian on the observed subspace is PAP. An initial
projection is part of the protocol. The limiting operator on the whole
space is thus exp(−itPAP/ħ)P. The proof gives a finite-n operator norm
estimate even for an infinite-rank projection, when A is bounded.
-/

@[expose] public section
noncomputable section
namespace QM.ProductFormula

open Bounded Perturbation Filter MeasureTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (h : Hbar) (A P : H →L[ℂ] H)

/-- One successful branch, including preparation in the subspace. -/
def compress (s : ℝ) : H →L[ℂ] H := P * evolve h A s * P

/-- Unitary motion in the measured subspace, with zero on the complement. -/
def confined (s : ℝ) : H →L[ℂ] H := evolve h (P * A * P) s * P

theorem compressed_selfAdjoint (ha : IsSelfAdjoint A) (hp : IsStarProjection P) :
    IsSelfAdjoint (P * A * P) := by
  change star _ = _
  rw [star_mul, star_mul, ha.star_eq, hp.isSelfAdjoint.star_eq, mul_assoc]

theorem commute_confined (hp : IsStarProjection P) (s : ℝ) :
    Commute (evolve h (P * A * P) s) P := by
  have hc : Commute (P * A * P) P := by
    change P * A * P * P = P * (P * A * P)
    rw [mul_assoc (P * A), hp.isIdempotentElem.eq, ← mul_assoc P (P * A),
      ← mul_assoc P P, hp.isIdempotentElem.eq]
  exact ((hc.smul_left (-Complex.I / (h.val : ℂ))).smul_left s).exp_left

theorem confined_range (hp : IsStarProjection P) (s : ℝ) :
    P * confined h A P s = confined h A P s := by
  rw [confined, ← mul_assoc, ← (commute_confined h A P hp s).eq,
    mul_assoc, hp.isIdempotentElem.eq]

theorem confined_power (hp : IsStarProjection P) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    confined h A P (t/n) ^ n = confined h A P t := by
  rw [confined, confined, (commute_confined h A P hp _).mul_pow, evolve_power h _ _ hn,
    hp.isIdempotentElem.pow_eq hn.ne']

theorem confined_contraction (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) :
    ‖confined h A P t‖ ≤ 1 :=
  (right_contraction hp.norm_le _).trans
    (norm_evolve_le_one h _ (compressed_selfAdjoint A P ha hp) _)

theorem compress_contraction (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) :
    ‖compress h A P t‖ ≤ 1 :=
  (right_contraction hp.norm_le _).trans ((left_contraction hp.norm_le _).trans
    (norm_evolve_le_one h A ha _))

/-- Two passages between the subspace and its complement are needed to
affect the amplitude of a successful return. -/
private theorem excursion_identity (hp : IsStarProjection P) (U G : H →L[ℂ] H) :
    (P * G - P * G * P) * U * P =
      P * (P * G - G * P) * (U * P - P * U) := by
  rw [mul_sub P, ← mul_assoc P P, hp.isIdempotentElem.eq, ← mul_assoc P G,
    mul_sub, ← mul_assoc, ← mul_assoc _ P U, sub_mul _ _ P, mul_assoc (P * G) P P,
    hp.isIdempotentElem.eq, sub_self, zero_mul, sub_zero]

theorem compress_error (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) :
    ‖compress h A P t - confined h A P t‖ ≤
      (‖A * P - P * A‖ / h.val) ^ 2 * (|t| ^ 2 / 2) := by
  let M := P * A * P
  let G := generator h A
  let f := fun s => evolve h M (t-s) * P * evolve h A s * P
  let g := fun s => evolve h M (t-s) *
    (P * (P * G - G * P) * (evolve h A s * P - P * evolve h A s))
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    refine ((((backward_derivative h M t s).mul_const P).mul
      (evolve_derivative h A s)).mul_const P).congr_deriv ?_
    have he : generator h M * P = P * G * P := by
      simp only [M, G, generator, smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc (P * A), hp.isIdempotentElem.eq]
    unfold g
    rw [← excursion_identity P hp, neg_mul, mul_assoc _ _ P, he]
    unfold G
    noncomm_ring
  have hu := evolve_continuous h A
  have hc : Continuous g :=
    ((evolve_continuous h M).comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul ((hu.mul continuous_const).sub (continuous_const.mul hu)))
  have hi : compress h A P t - confined h A P t = ∫ s in (0 : ℝ)..t, g s := by
    simpa [f, M, compress, confined, mul_assoc, hp.isIdempotentElem.eq] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hc.intervalIntegrable 0 t)).symm
  rw [hi]
  apply integral_linear_bound
  intro s
  have h₁ : ‖P * (P * G - G * P)‖ ≤ ‖A * P - P * A‖ / h.val := by
    refine (left_contraction hp.norm_le _).trans (le_of_eq ?_)
    rw [norm_sub_rev, commutator_generator, norm_generator]
  have h₂ := commutator_bound h A P ha s
  rw [commutator_generator, norm_generator] at h₂
  refine (left_contraction (norm_evolve_le_one h M (compressed_selfAdjoint A P ha hp) _) _).trans ?_
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ h₂ (norm_nonneg _)
    (div_nonneg (norm_nonneg _) h.2.le)).trans (le_of_eq (by ring)))

theorem zeno_error (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ)
    {n : ℕ} (hn : 0 < n) :
    ‖compress h A P (t / n) ^ n - confined h A P t‖ ≤
      (‖A * P - P * A‖ / h.val) ^ 2 * (t ^ 2 / 2) / n := by
  have he := subdivision_error _ _ (compress_contraction h A P ha hp)
    (confined_contraction h A P ha hp) (compress_error h A P ha hp) t hn
  rwa [confined_power _ _ _ hp _ hn] at he

/-- Operator-norm convergence, with no rank assumption on P. -/
theorem zeno (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) :
    Tendsto (fun n : ℕ => compress h A P (t / n) ^ n) atTop (𝓝 (confined h A P t)) :=
  limit_of_error (fun _ hn => zeno_error h A P ha hp t hn)

theorem survival_limit (ha : IsSelfAdjoint A) (hp : IsStarProjection P) (t : ℝ) (x : H) :
    Tendsto (fun n : ℕ => ‖(compress h A P (t/n) ^ n) x‖ ^ 2) atTop
      (𝓝 (Projective.weight P x)) := by
  let ev := ContinuousLinearMap.apply ℂ H x
  have hlim := ((ev.continuous.tendsto _).comp (zeno h A P ha hp t)).norm.pow 2
  change Tendsto (fun n : ℕ => ‖(compress h A P (t/n) ^ n) x‖ ^ 2) atTop
    (𝓝 (‖confined h A P t x‖ ^ 2)) at hlim
  change Tendsto (fun n : ℕ => ‖(compress h A P (t/n) ^ n) x‖ ^ 2) atTop
    (𝓝 (‖evolve h (P * A * P) t (P x)‖ ^ 2)) at hlim
  rw [norm_evolve h _ (compressed_selfAdjoint A P ha hp)] at hlim
  exact hlim

end QM.ProductFormula
