module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An exact CHSH test

The same four-term expression is evaluated on classical ensembles and on an
explicit entangled pair of spins. The classical proof allows stochastic local
responses. The Hilbert-space upper bound holds in arbitrary dimension.
The two-qubit realization uses the Bell state Φ⁺ and coplanar measurements.
-/

@[expose] public section
noncomputable section
namespace QM.Bell

open MeasureTheory
open scoped Kronecker

/-- The two settings are indexed by false and true at each station. -/
def chsh (E : Bool → Bool → ℝ) : ℝ :=
  E false false + E false true + E true false - E true true

/-- Equal signs contribute +1 and opposite signs contribute −1. -/
def productAverage (p : Bool → Bool → ℝ) : ℝ :=
  p true true + p false false - p true false - p false true

/-! ## Local hidden-variable models -/

/-- At a fixed hidden variable the conditional product expectation factors.
The local conditional means lie in [-1,1], allowing local randomness. -/
theorem classical_pointwise (a b : Bool → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    |chsh (fun i j => a i * b j)| ≤ 2 := by
  have bound (i : Bool) (r : ℝ) : |a i * r| ≤ |r| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg r)).trans_eq (one_mul _)
  calc
    _ = |a false * (b false + b true) + a true * (b false - b true)| := by
      unfold chsh
      congr 1
      ring
    _ ≤ |a false * (b false + b true)| + |a true * (b false - b true)| :=
      abs_add_le _ _
    _ ≤ |b false + b true| + |b false - b true| := add_le_add (bound _ _) (bound _ _)
    _ ≤ 2 := by
      obtain ⟨h₀, h₁⟩ := abs_le.mp (hb false)
      obtain ⟨h₂, h₃⟩ := abs_le.mp (hb true)
      rcases abs_choice (b false + b true) with h | h <;>
        rcases abs_choice (b false - b true) with k | k <;>
        rw [h, k] <;> linarith

/-- A finite ensemble with one probability mass function shared by all four settings. -/
theorem classical_bound_finite {Λ : Type*} [Fintype Λ]
    (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (hw₁ : ∑ l, w l = 1)
    (a b : Bool → Λ → ℝ) (ha : ∀ i l, |a i l| ≤ 1) (hb : ∀ j l, |b j l| ≤ 1) :
    |chsh (fun i j => ∑ l, w l * (a i l * b j l))| ≤ 2 := by
  let S (l : Λ) := chsh (fun i j => a i l * b j l)
  have hS (l : Λ) : |S l| ≤ 2 :=
    classical_pointwise (fun i => a i l) (fun j => b j l) (fun i => ha i l) (fun j => hb j l)
  calc
    _ = |∑ l, w l * S l| := by
      simp only [S, chsh, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ ∑ l, |w l * S l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, w l * 2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_of_nonneg (hw l)]
      exact mul_le_mul_of_nonneg_left (hS l) (hw l)
    _ = 2 := by rw [← Finset.sum_mul, hw₁, one_mul]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The same normalized source measure is used for each pair of settings.
Each local response function sees only its own setting and the source variable. -/
def classicalCorrelation (a b : Bool → Ω → ℝ) (i j : Bool) : ℝ :=
  ∫ l, a i l * b j l ∂μ

/-- CHSH for arbitrary probability spaces and measurable local conditional means. -/
theorem classical_bound (a b : Bool → Ω → ℝ)
    (hma : ∀ i, Measurable (a i)) (hmb : ∀ j, Measurable (b j))
    (ha : ∀ i l, |a i l| ≤ 1) (hb : ∀ j l, |b j l| ≤ 1) :
    |chsh (classicalCorrelation μ a b)| ≤ 2 := by
  have hint (i j : Bool) : Integrable (fun l => a i l * b j l) μ := by
    refine Integrable.of_bound ((hma i).mul (hmb j)).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun l => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha i l)).trans (hb j l)
  let S (l : Ω) := chsh (fun i j => a i l * b j l)
  have hS : ∀ᵐ l ∂μ, ‖S l‖ ≤ 2 := Filter.Eventually.of_forall fun l => by
    rw [Real.norm_eq_abs]
    exact classical_pointwise (fun i => a i l) (fun j => b j l) (fun i => ha i l) (fun j => hb j l)
  have hexp : chsh (classicalCorrelation μ a b) = ∫ l, S l ∂μ := by
    have h₁ : Integrable (fun l => a false l * b false l + a false l * b true l) μ :=
      (hint false false).add (hint false true)
    have h₂ : Integrable (fun l =>
        a false l * b false l + a false l * b true l + a true l * b false l) μ :=
      h₁.add (hint true false)
    unfold S chsh classicalCorrelation
    rw [integral_sub h₂ (hint true true), integral_add h₁ (hint true false),
      integral_add (hint false false) (hint false true)]
  rw [hexp, ← Real.norm_eq_abs]
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hS

end Probability

/-! ## The quantum upper bound -/

/-- A self-adjoint observable squaring to the identity has outcomes in {-1,+1}. -/
def IsDichotomic {R : Type*} [Star R] [Mul R] [One R] (A : R) : Prop :=
  IsSelfAdjoint A ∧ A * A = 1

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem abs_re_inner_le (x y : H) (hx : ‖x‖ = 1) :
    |(inner ℂ x y).re| ≤ ‖y‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [hx, one_mul] using norm_inner_le_norm (𝕜 := ℂ) x y

/-- Cauchy–Schwarz bounds the two terms by the lengths of a sum and a difference.
The parallelogram identity fixes the sum of their squared lengths. -/
theorem vector_bound (a b : Bool → H) (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1) :
    |chsh (fun i j => (inner ℂ (a i) (b j)).re)| ≤ 2 * Real.sqrt 2 := by
  calc
    _ = |(inner ℂ (a false) (b false + b true)).re +
          (inner ℂ (a true) (b false - b true)).re| := by
      rw [chsh, inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re]
      congr 1
      ring
    _ ≤ |(inner ℂ (a false) (b false + b true)).re| +
          |(inner ℂ (a true) (b false - b true)).re| := abs_add_le _ _
    _ ≤ ‖b false + b true‖ + ‖b false - b true‖ :=
      add_le_add (abs_re_inner_le _ _ (ha false)) (abs_re_inner_le _ _ (ha true))
    _ ≤ 2 * Real.sqrt 2 := by
      have hp := parallelogram_law_with_norm ℂ (b false) (b true)
      rw [hb, hb] at hp
      apply (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (‖b false + b true‖ - ‖b false - b true‖)]

variable [CompleteSpace H]

theorem dichotomic_norm {A : H →L[ℂ] H} (hA : IsDichotomic A) (v : H) :
    ‖A v‖ = ‖v‖ := by
  have hu : A ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, hA.1.star_eq]
    exact ⟨hA.2, hA.2⟩
  exact ContinuousLinearMap.norm_map_of_mem_unitary hu v

/-- Tsirelson's bound for pure states in any complex Hilbert space.
The estimate of the real parts holds even without cross-party commutation.
The separated local operators below do commute. -/
theorem tsirelson_bound (v : H) (hv : ‖v‖ = 1) (A B : Bool → H →L[ℂ] H)
    (hA : ∀ i, IsDichotomic (A i)) (hB : ∀ j, IsDichotomic (B j)) :
    |chsh (fun i j => (inner ℂ v (A i (B j v))).re)| ≤ 2 * Real.sqrt 2 := by
  have h (i j : Bool) : inner ℂ v (A i (B j v)) = inner ℂ (A i v) (B j v) := by
    have e := ContinuousLinearMap.adjoint_inner_right (A i) v (B j v)
    rwa [← ContinuousLinearMap.star_eq_adjoint, (hA i).1.star_eq] at e
  simp_rw [h]
  exact vector_bound (fun i => A i v) (fun j => B j v)
    (fun i => (dichotomic_norm (hA i) v).trans hv)
    (fun j => (dichotomic_norm (hB j) v).trans hv)

end Hilbert

/-! ## Local operators, Born weights and marginalization -/

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ
abbrev BasisIndex := Fin 2 × Fin 2
abbrev Joint := Matrix BasisIndex BasisIndex ℂ
abbrev Space := EuclideanSpace ℂ BasisIndex

local notation "asJointOp" => Matrix.toEuclideanCLM (n := BasisIndex) (𝕜 := ℂ)

/-- Real part of the vector expectation. It is additive in the operator. -/
def mean (v : Space) : Joint →+ ℝ where
  toFun M := (inner ℂ v (asJointOp M v)).re
  map_zero' := by simp
  map_add' M N := by simp [inner_add_right]

theorem mean_eq (v : Space) (M : Joint) :
    mean v M = (inner ℂ v (asJointOp M v)).re := rfl

/-- An orthogonal projection has expectation equal to its Born weight. -/
theorem mean_projection (v : Space) {P : Joint} (hp : IsStarProjection P) :
    mean v P = ‖asJointOp P v‖ ^ 2 := by
  let Q : Space →L[ℂ] Space := asJointOp P
  have hQ : IsStarProjection Q := hp.map asJointOp
  have hfix : Q (Q v) = Q v := by
    change (Q * Q) v = _
    rw [hQ.isIdempotentElem.eq]
  have h := ContinuousLinearMap.adjoint_inner_right Q v (Q v)
  rw [← ContinuousLinearMap.star_eq_adjoint, hQ.isSelfAdjoint.star_eq, hfix] at h
  change (inner ℂ v (Q v)).re = ‖Q v‖ ^ 2
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (Q v)

private theorem star_tensor (A B : Local) : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

theorem tensor_projection {P Q : Local} (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    IsStarProjection (P ⊗ₖ Q) := by
  rw [isStarProjection_iff', ← Matrix.mul_kronecker_mul, star_tensor,
    hp.isIdempotentElem.eq, hq.isIdempotentElem.eq,
    hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
  exact ⟨rfl, rfl⟩

/-- Alice's and Bob's operations act on different tensor factors. -/
theorem local_commute (A B : Local) :
    Commute (A ⊗ₖ (1 : Local)) ((1 : Local) ⊗ₖ B) := by
  change (A ⊗ₖ (1 : Local)) * ((1 : Local) ⊗ₖ B) =
    ((1 : Local) ⊗ₖ B) * (A ⊗ₖ (1 : Local))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul,
    mul_one]

theorem tensor_dichotomic {A B : Local} (hA : IsDichotomic A) (hB : IsDichotomic B) :
    IsDichotomic (asJointOp (A ⊗ₖ B)) := by
  constructor
  · apply IsSelfAdjoint.map asJointOp
    rw [isSelfAdjoint_iff, star_tensor, hA.1.star_eq, hB.1.star_eq]
  · rw [← map_mul, ← Matrix.mul_kronecker_mul, hA.2, hB.2, Matrix.one_kronecker_one, map_one]

theorem quantum_bound (v : Space) (hv : ‖v‖ = 1) (A B : Bool → Local)
    (hA : ∀ i, IsDichotomic (A i)) (hB : ∀ j, IsDichotomic (B j)) :
    |chsh (fun i j => mean v (A i ⊗ₖ B j))| ≤ 2 * Real.sqrt 2 := by
  have ho : IsDichotomic (1 : Local) := ⟨IsSelfAdjoint.one _, one_mul _⟩
  have he (i j : Bool) : asJointOp (A i ⊗ₖ B j) =
      asJointOp (A i ⊗ₖ (1 : Local)) * asJointOp ((1 : Local) ⊗ₖ B j) := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  simp_rw [mean_eq, he]
  exact tsirelson_bound v hv (fun i => asJointOp (A i ⊗ₖ (1 : Local)))
    (fun j => asJointOp ((1 : Local) ⊗ₖ B j))
    (fun i => tensor_dichotomic (hA i) ho) (fun j => tensor_dichotomic ho (hB j))

/-- Summing over Bob's outcomes removes his choice of complete local measurement.
Positivity plays no role in this marginal identity. -/
theorem no_signalling_to_alice {β : Type*} [Fintype β] (v : Space) (P : Local)
    (Q : β → Local) (hQ : ∑ j, Q j = 1) :
    ∑ j, mean v (P ⊗ₖ Q j) = mean v (P ⊗ₖ (1 : Local)) := by
  rw [← map_sum, ← hQ]
  apply congrArg (mean v)
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

/-- The corresponding statement for Bob's marginal. -/
theorem no_signalling_to_bob {α : Type*} [Fintype α] (v : Space) (Q : Local)
    (P : α → Local) (hP : ∑ i, P i = 1) :
    ∑ i, mean v (P i ⊗ₖ Q) = mean v ((1 : Local) ⊗ₖ Q) := by
  rw [← map_sum, ← hP]
  apply congrArg (mean v)
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

/-! ## Two normalized, entangled vectors -/

/-- This equals 1/√2 and is used for both amplitudes and diagonal directions. -/
def r : ℝ := Real.sqrt 2 / 2

theorem r_sq : r ^ 2 = 1 / 2 := by
  rw [r, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem r_sq_complex : (r : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, r_sq]
  norm_num

private theorem r_ne_zero_complex : (r : ℂ) ≠ 0 := by
  intro h
  have h' := r_sq_complex
  rw [h] at h'
  norm_num at h'

/-- Φ⁺ = (|00⟩ + |11⟩)/√2. -/
def phi : Space := WithLp.toLp 2 fun p : BasisIndex =>
  if p.1 = p.2 then (r : ℂ) else 0

/-- Ψ⁻ = (|01⟩ − |10⟩)/√2. -/
def singlet : Space := WithLp.toLp 2 fun p : BasisIndex =>
  if p = (0, 1) then (r : ℂ) else if p = (1, 0) then -(r : ℂ) else 0

@[simp] theorem norm_phi : ‖phi‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
    phi, Complex.norm_real, Real.norm_eq_abs, sq_abs, r_sq]
  norm_num

@[simp] theorem norm_singlet : ‖singlet‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
    singlet, Complex.norm_real, Real.norm_eq_abs, sq_abs, r_sq]
  norm_num

/-- A pure two-qubit state is a product when its amplitudes factor by party. -/
def IsProduct (v : Space) : Prop :=
  ∃ a b : Fin 2 → ℂ, ∀ i j, v (i, j) = a i * b j

/-- A product vector has zero determinant in its 2 × 2 coefficient array. -/
theorem product_det_zero {v : Space} (h : IsProduct v) :
    v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0) = 0 := by
  obtain ⟨a, b, hab⟩ := h
  simp only [hab]
  ring

theorem phi_entangled : ¬ IsProduct phi := by
  intro h
  have he := product_det_zero h
  simp [phi, PiLp.toLp_apply] at he
  exact r_ne_zero_complex (by rw [he, Complex.ofReal_zero])

theorem singlet_entangled : ¬ IsProduct singlet := by
  intro h
  have he := product_det_zero h
  simp [singlet, PiLp.toLp_apply] at he
  exact r_ne_zero_complex (by rw [he, Complex.ofReal_zero])

private theorem joint_apply (M : Joint) (v : Space) (i : BasisIndex) :
    asJointOp M v i =
      (M i (0, 0) * v (0, 0) + M i (0, 1) * v (0, 1)) +
      (M i (1, 0) * v (1, 0) + M i (1, 1) * v (1, 1)) := by
  change M.mulVec v.ofLp i = _
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- In the Φ⁺ state only four entries of a joint observable contribute. -/
theorem mean_phi (M : Joint) :
    mean phi M = ((M (0, 0) (0, 0) + M (0, 0) (1, 1) +
      M (1, 1) (0, 0) + M (1, 1) (1, 1)) / 2).re := by
  rw [mean_eq]
  apply congrArg Complex.re
  calc
    _ = (M (0, 0) (0, 0) + M (0, 0) (1, 1) +
        M (1, 1) (0, 0) + M (1, 1) (1, 1)) * (r : ℂ) ^ 2 := by
      simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        RCLike.inner_apply, joint_apply]
      simp [phi, PiLp.toLp_apply]
      ring
    _ = _ := by rw [r_sq_complex]; ring

theorem mean_singlet (M : Joint) :
    mean singlet M = ((M (0, 1) (0, 1) - M (0, 1) (1, 0) -
      M (1, 0) (0, 1) + M (1, 0) (1, 0)) / 2).re := by
  rw [mean_eq]
  apply congrArg Complex.re
  calc
    _ = (M (0, 1) (0, 1) - M (0, 1) (1, 0) -
        M (1, 0) (0, 1) + M (1, 0) (1, 0)) * (r : ℂ) ^ 2 := by
      simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        RCLike.inner_apply, joint_apply]
      simp [singlet, PiLp.toLp_apply]
      ring
    _ = _ := by rw [r_sq_complex]; ring

/-! ## The local analyzers and their joint outcome law -/

/-- A unit direction in the xz plane. -/
structure Setting where
  x : ℝ
  z : ℝ
  unit : x ^ 2 + z ^ 2 = 1

/-- Pauli observable xX + zZ with outcomes ±1. -/
def observable (a : Setting) : Local := !![(a.z : ℂ), a.x; a.x, -(a.z : ℂ)]

theorem observable_dichotomic (a : Setting) : IsDichotomic (observable a) := by
  constructor
  · rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [observable]
  · calc
      _ = ((a.x ^ 2 + a.z ^ 2 : ℝ) : ℂ) • (1 : Local) := by
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [observable, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = _ := by rw [a.unit, Complex.ofReal_one, one_smul]

/-- The label true means +1, false means -1. -/
def sign (o : Bool) : ℝ := if o then 1 else -1

/-- The spectral projector for one outcome of a local analyzer. -/
def event (a : Setting) (o : Bool) : Local :=
  (2 : ℂ)⁻¹ • (1 + (sign o : ℂ) • observable a)

theorem event_projection (a : Setting) (o : Bool) : IsStarProjection (event a o) := by
  let M := (sign o : ℂ) • observable a
  have hstar : star M = M := by
    simp [M, star_smul, (observable_dichotomic a).1.star_eq]
  have hsq : M * M = 1 := by
    cases o <;> simp [M, sign, (observable_dichotomic a).2]
  have hh : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  change IsStarProjection ((2 : ℂ)⁻¹ • (1 + M))
  rw [isStarProjection_iff']
  constructor
  · rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, hsq,
      add_comm M 1, smul_add, ← add_smul, hh, one_smul]
  · simp [star_smul, hstar]

theorem event_complete (a : Setting) : event a false + event a true = 1 := by
  unfold event
  rw [← smul_add, inv_smul_eq_iff₀ (two_ne_zero : (2 : ℂ) ≠ 0), two_smul]
  rw [add_add_add_comm]
  simp [sign]

theorem event_eigenvalue (a : Setting) (o : Bool) :
    observable a * event a o = (sign o : ℂ) • event a o := by
  rw [event, mul_smul_comm, mul_add, mul_one, mul_smul_comm, (observable_dichotomic a).2]
  cases o <;> simp [sign, smul_add, add_comm]

/-- Expected product of the two local outcomes on a Φ⁺ pair. -/
def correlation (a b : Setting) : ℝ :=
  mean phi (observable a ⊗ₖ observable b)

theorem correlation_eq (a b : Setting) :
    correlation a b = a.x * b.x + a.z * b.z := by
  rw [correlation, mean_phi]
  simp [observable]
  ring

theorem singlet_correlation (a b : Setting) :
    mean singlet (observable a ⊗ₖ observable b) = -(a.x * b.x + a.z * b.z) := by
  rw [mean_singlet]
  simp [observable]
  ring

/-- Probability for a particular pair of outcomes in the Φ⁺ experiment. -/
def joint (a b : Setting) (s t : Bool) : ℝ :=
  mean phi (event a s ⊗ₖ event b t)

theorem joint_born (a b : Setting) (s t : Bool) :
    joint a b s t = ‖asJointOp (event a s ⊗ₖ event b t) phi‖ ^ 2 :=
  mean_projection phi (tensor_projection (event_projection a s) (event_projection b t))

theorem joint_nonneg (a b : Setting) (s t : Bool) : 0 ≤ joint a b s t := by
  rw [joint_born]
  exact sq_nonneg _

theorem joint_eq (a b : Setting) (s t : Bool) :
    joint a b s t = (1 + sign s * sign t * correlation a b) / 4 := by
  have hre : ((2 : ℂ)⁻¹).re = 1 / 2 := by rw [← one_div, Complex.div_ofNat_re, Complex.one_re]
  have him : ((2 : ℂ)⁻¹).im = 0 := by
    rw [← one_div, Complex.div_ofNat_im, Complex.one_im, zero_div]
  rw [joint, mean_phi, correlation_eq]
  simp [event, observable, hre, him]
  ring

/-- Each party sees an unbiased bit for every remote choice. -/
theorem alice_marginal (a b : Setting) (s : Bool) :
    joint a b s false + joint a b s true = 1 / 2 := by
  rw [joint_eq, joint_eq]
  simp [sign]
  ring

theorem bob_marginal (a b : Setting) (t : Bool) :
    joint a b false t + joint a b true t = 1 / 2 := by
  rw [joint_eq, joint_eq]
  cases t <;> simp [sign] <;> ring

theorem joint_normalized (a b : Setting) :
    (joint a b false false + joint a b false true) +
      (joint a b true false + joint a b true true) = 1 := by
  rw [alice_marginal, alice_marginal]
  norm_num

/-- The operator expectation equals the average product of the recorded signs. -/
theorem correlation_from_joint (a b : Setting) :
    correlation a b = productAverage (joint a b) := by
  simp [productAverage, joint_eq, sign]
  ring

/-! ## The four settings and the exact violation -/

/-- Alice chooses Z or X. -/
def alice : Bool → Setting
  | false => ⟨0, 1, by norm_num⟩
  | true => ⟨1, 0, by norm_num⟩

/-- Bob chooses the two bisectors between Alice's axes. -/
def bob : Bool → Setting
  | false => ⟨r, r, by rw [r_sq]; norm_num⟩
  | true => ⟨-r, r, by rw [neg_sq, r_sq]; norm_num⟩

def experiment (i j : Bool) : ℝ := correlation (alice i) (bob j)

theorem chsh_exact : chsh experiment = 2 * Real.sqrt 2 := by
  simp [chsh, experiment, correlation_eq, alice, bob, r]
  ring

/-- The score can also be read directly from the four joint outcome distributions. -/
theorem chsh_from_joint :
    chsh (fun i j => productAverage (joint (alice i) (bob j))) = 2 * Real.sqrt 2 := by
  simp_rw [← correlation_from_joint]
  exact chsh_exact

theorem chsh_violation : 2 < chsh experiment := by
  rw [chsh_exact]
  linarith [Real.one_lt_sqrt_two]

/-- The four settings achieve the maximal quantum score. -/
theorem chsh_optimal (v : Space) (hv : ‖v‖ = 1) (A B : Bool → Local)
    (hA : ∀ i, IsDichotomic (A i)) (hB : ∀ j, IsDichotomic (B j)) :
    |chsh (fun i j => mean v (A i ⊗ₖ B j))| ≤ chsh experiment := by
  rw [chsh_exact]
  exact quantum_bound v hv A B hA hB

theorem singlet_chsh :
    chsh (fun i j => mean singlet (observable (alice i) ⊗ₖ observable (bob j))) =
      -(2 * Real.sqrt 2) := by
  simp [chsh, singlet_correlation, alice, bob, r]
  ring

/-- No model with the stated locality and shared-source assumptions has this table. -/
theorem no_local_model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Bool → Ω → ℝ)
    (hma : ∀ i, Measurable (a i)) (hmb : ∀ j, Measurable (b j))
    (ha : ∀ i l, |a i l| ≤ 1) (hb : ∀ j l, |b j l| ≤ 1) :
    classicalCorrelation μ a b ≠ experiment := by
  intro he
  have h := classical_bound μ a b hma hmb ha hb
  rw [he] at h
  exact (not_le_of_gt chsh_violation) ((le_abs_self _).trans h)

/-! ## No-signalling alone permits larger scores -/

/-- A Popescu–Rohrlich box. The outcomes disagree exactly when both settings are true. -/
def prBox (i j s t : Bool) : ℝ :=
  if (s != t) = (i && j) then 1 / 2 else 0

theorem pr_nonneg (i j s t : Bool) : 0 ≤ prBox i j s t := by
  unfold prBox
  split <;> norm_num

theorem pr_alice_marginal (i j s : Bool) :
    prBox i j s false + prBox i j s true = 1 / 2 := by
  cases i <;> cases j <;> cases s <;> norm_num [prBox]

theorem pr_bob_marginal (i j t : Bool) :
    prBox i j false t + prBox i j true t = 1 / 2 := by
  cases i <;> cases j <;> cases t <;> norm_num [prBox]

theorem pr_normalized (i j : Bool) :
    (prBox i j false false + prBox i j false true) +
      (prBox i j true false + prBox i j true true) = 1 := by
  rw [pr_alice_marginal, pr_alice_marginal]
  norm_num

def prCorrelation (i j : Bool) : ℝ := productAverage (prBox i j)

theorem pr_chsh : chsh prCorrelation = 4 := by
  norm_num [chsh, prCorrelation, productAverage, prBox]

/-- No unit vector and dichotomic operators on any complex Hilbert space
produce the Popescu–Rohrlich correlation table. -/
theorem pr_no_quantum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) (hv : ‖v‖ = 1) (A B : Bool → H →L[ℂ] H)
    (hA : ∀ i, IsDichotomic (A i)) (hB : ∀ j, IsDichotomic (B j)) :
    (fun i j => (inner ℂ v (A i (B j v))).re) ≠ prCorrelation := by
  intro he
  have h := tsirelson_bound v hv A B hA hB
  rw [he, pr_chsh, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 2)]

end QM.Bell
end
