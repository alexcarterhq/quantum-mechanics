module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin one half in a constant transverse field

The initial state has spin up along z. The Hamiltonian is ħωX/2 with signed
angular frequency ω. Measuring Z or Y on independently prepared copies tests
both the transition probability and the relative phase. A second experiment
measures Y immediately after a successful negative Z outcome.
-/

@[expose] public section

noncomputable section
namespace QM.Spin

open Complex

/-- Hilbert space with the positive Z eigenstate first in the standard basis. -/
abbrev Space := EuclideanSpace ℂ (Fin 2)

/-- Complex-linear bounded operators on the spin space. -/
abbrev Op := Space →L[ℂ] Space

/-- Spin up along z. -/
def initial : Space := !₂[1, 0]

/-- Spin down along z. -/
def down : Space := !₂[0, 1]

/-- The Pauli X operator interchanges the two basis states. -/
def pauliX : Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) !![0, 1; 1, 0]

/-- The positive eigenstate of Y has relative amplitude +i. -/
def pauliY : Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) !![0, -I; I, 0]

/-- The Pauli Z operator in its eigenbasis. -/
def pauliZ : Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) !![1, 0; 0, -1]

/-- The field strength and the sign of the magnetic moment enter through ω. -/
def hamiltonian (hbar ω : ℝ) : Op := ((hbar * ω / 2 : ℝ) : ℂ) • pauliX

/-- Spectral projection of Z onto eigenvalue -1. -/
def zMinus : Op := (2 : ℂ)⁻¹ • (1 - pauliZ)

/-- Spectral projection of Y onto eigenvalue +1. -/
def yPlus : Op := (2 : ℂ)⁻¹ • (1 + pauliY)

/-- The two components of a matrix-vector product in the chosen basis. -/
theorem mat_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Space) (i : Fin 2) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) M v i = M i 0 * v 0 + M i 1 * v 1 := by
  change M.mulVec v.ofLp i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem isSelfAdjoint_pauliX : IsSelfAdjoint pauliX := by
  unfold pauliX
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isSelfAdjoint_pauliY : IsSelfAdjoint pauliY := by
  unfold pauliY
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isSelfAdjoint_pauliZ : IsSelfAdjoint pauliZ := by
  unfold pauliZ
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isSelfAdjoint_hamiltonian (hbar ω : ℝ) :
    IsSelfAdjoint (hamiltonian hbar ω) := by
  unfold hamiltonian
  exact IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) isSelfAdjoint_pauliX

theorem pauliX_sq : pauliX * pauliX = 1 := by
  unfold pauliX
  rw [← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  unfold pauliY
  rw [← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  unfold pauliZ
  rw [← map_mul, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Fix the orientation of the three measurement axes. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = I • pauliZ := by
  rw [pauliX, pauliY, pauliZ, ← map_mul, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem positiveProjection {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    [StarModule ℂ D] (A : D) (hA : IsSelfAdjoint A) (h2 : A * A = 1) :
    IsStarProjection ((2 : ℂ)⁻¹ • (1 + A)) := by
  rw [isStarProjection_iff']
  constructor
  · have hh : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, h2,
      add_comm A 1, smul_add, ← add_smul, hh, one_smul]
  · rw [star_smul, star_add, star_one, hA.star_eq]
    simp

private theorem negativeProjection {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    [StarModule ℂ D] (A : D) (hA : IsSelfAdjoint A) (h2 : A * A = 1) :
    IsStarProjection ((2 : ℂ)⁻¹ • (1 - A)) := by
  rw [sub_eq_add_neg]
  exact positiveProjection (-A) hA.neg (by simp [h2])

theorem isStarProjection_zMinus : IsStarProjection zMinus := by
  exact negativeProjection pauliZ isSelfAdjoint_pauliZ pauliZ_sq

theorem isStarProjection_yPlus : IsStarProjection yPlus :=
  positiveProjection pauliY isSelfAdjoint_pauliY pauliY_sq

private theorem positiveProjection_fixed_iff (A : Op) (v : Space) :
    ((2 : ℂ)⁻¹ • (1 + A)) v = v ↔ A v = v := by
  change (2 : ℂ)⁻¹ • (v + A v) = v ↔ A v = v
  rw [inv_smul_eq_iff₀ (two_ne_zero : (2 : ℂ) ≠ 0), two_smul, add_right_inj]

/-- The range of the negative Z test is exactly the negative Z eigenspace. -/
theorem zMinus_fixed_iff (v : Space) : zMinus v = v ↔ pauliZ v = -v := by
  rw [zMinus, sub_eq_add_neg, positiveProjection_fixed_iff, neg_apply,
    neg_eq_iff_eq_neg]

/-- The range of the positive Y test is exactly the positive Y eigenspace. -/
theorem yPlus_fixed_iff (v : Space) : yPlus v = v ↔ pauliY v = v :=
  positiveProjection_fixed_iff pauliY v

@[simp] theorem zMinus_zero (v : Space) : zMinus v 0 = 0 := by
  simp [zMinus, pauliZ, mat_apply]

@[simp] theorem zMinus_one (v : Space) : zMinus v 1 = v 1 := by
  simp [zMinus, pauliZ, mat_apply]
  ring

theorem yPlus_zero (v : Space) : yPlus v 0 = (v 0 - I * v 1) / 2 := by
  simp [yPlus, pauliY, mat_apply]
  ring

theorem yPlus_one (v : Space) : yPlus v 1 = (v 1 + I * v 0) / 2 := by
  simp [yPlus, pauliY, mat_apply]
  ring

/-! ## Preparation and time evolution -/

/-- The two amplitudes for the initial condition prepared along +z. -/
def psi (ω t : ℝ) : Space :=
  (Real.cos (ω * t / 2) : ℂ) • initial + (-I * (Real.sin (ω * t / 2) : ℂ)) • down

theorem psi_fst (ω t : ℝ) : psi ω t 0 = (Real.cos (ω * t / 2) : ℂ) := by
  simp [psi, initial, down]

theorem psi_snd (ω t : ℝ) : psi ω t 1 = -I * (Real.sin (ω * t / 2) : ℂ) := by
  simp [psi, initial, down]

@[simp] theorem psi_zero (ω : ℝ) : psi ω 0 = initial := by
  simp [psi]

/-- Converting to the convention H = −ħωX/2 reverses the signed frequency. -/
theorem hamiltonian_reverse (hbar ω : ℝ) :
    hamiltonian hbar (-ω) = -hamiltonian hbar ω := by
  rw [hamiltonian, hamiltonian, mul_neg, neg_div, Complex.ofReal_neg]
  exact neg_smul ((hbar * ω / 2 : ℝ) : ℂ) pauliX

/-- The convention with a minus sign in H has +i in the lower amplitude. -/
theorem psi_reverse (ω t : ℝ) :
    psi (-ω) t =
      (Real.cos (ω * t / 2) : ℂ) • initial + (I * (Real.sin (ω * t / 2) : ℂ)) • down := by
  simp [psi, neg_mul, neg_div]

@[simp] theorem norm_psi (ω t : ℝ) : ‖psi ω t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, psi_fst, psi_snd]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.cos_sq_add_sin_sq, one_pow]

@[simp] theorem norm_initial : ‖initial‖ = 1 := by
  simpa only [psi_zero] using norm_psi 0 0

/-- Schrödinger's equation in generator form, for real time and any positive ħ. -/
theorem hasDerivAt_psi (hbar ω t : ℝ) (hh : 0 < hbar) :
    HasDerivAt (psi ω) ((-I / (hbar : ℂ)) • hamiltonian hbar ω (psi ω t)) t := by
  have harg : HasDerivAt (fun s : ℝ => ω * s / 2) (ω / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).div_const 2
  have hscale : (-I / (hbar : ℂ)) * ((hbar * ω / 2 : ℝ) : ℂ) =
      -I * ((ω / 2 : ℝ) : ℂ) := by
    have hne : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    push_cast
    field_simp
  have hd := (harg.cos.ofReal_comp.smul_const initial).add
    ((harg.sin.ofReal_comp.const_mul (-I)).smul_const down)
  refine hd.congr_deriv ?_
  rw [hamiltonian, smul_apply, smul_smul, hscale]
  apply PiLp.ext
  intro i
  fin_cases i <;> apply Complex.ext <;>
    simp [pauliX, psi, initial, down, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

/-- A full rotation changes the sign of the spinor. -/
theorem psi_full_turn (ω t : ℝ) (h : ω * t = 2 * Real.pi) :
    psi ω t = -initial := by
  rw [psi, h, show 2 * Real.pi / 2 = Real.pi by ring]
  simp

theorem psi_two_turns (ω t : ℝ) (h : ω * t = 4 * Real.pi) :
    psi ω t = initial := by
  rw [psi, h, show 4 * Real.pi / 2 = 2 * Real.pi by ring]
  simp

/-! ## Projective probabilities and state update -/

/-- Born weight of a projected vector. It is a probability for a unit input and
an orthogonal projection. Unnormalized inputs also encode joint probabilities. -/
def prob (P : Op) (v : Space) : ℝ := ‖P v‖ ^ 2

theorem prob_phase (P : Op) (v : Space) (z : ℂ) (hz : ‖z‖ = 1) :
    prob P (z • v) = prob P v := by
  simp [prob, norm_smul, hz]

theorem prob_full_turn (P : Op) (ω t : ℝ) (h : ω * t = 2 * Real.pi) :
    prob P (psi ω t) = prob P initial := by
  rw [psi_full_turn ω t h]
  simp [prob]

/-- A selective projective update is only defined for an outcome of positive weight. -/
def postSelect (P : Op) (v : Space) (_ : 0 < prob P v) : Space :=
  ‖P v‖⁻¹ • P v

theorem norm_postSelect (P : Op) (v : Space) (h : 0 < prob P v) :
    ‖postSelect P v h‖ = 1 := by
  have hn : ‖P v‖ ≠ 0 := by
    intro heq
    simp [prob, heq] at h
  rw [postSelect, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hn]

/-- The updated vector predicts the usual ratio of joint to marginal probability. -/
theorem prob_conditional (P Q : Op) (v : Space) (h : 0 < prob P v) :
    prob Q (postSelect P v h) = prob Q (P v) / prob P v := by
  unfold prob postSelect
  rw [Q.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow, div_eq_mul_inv, mul_comm]

/-- Repeating the selected projective test immediately yields certainty. -/
theorem prob_repeat (P : Op) (hP : IsStarProjection P) (v : Space) (h : 0 < prob P v) :
    prob P (postSelect P v h) = 1 := by
  have hfix : P (P v) = P v := by
    change (P * P) v = _
    rw [hP.isIdempotentElem.eq]
  have hu : P (postSelect P v h) = postSelect P v h := by
    rw [postSelect, P.map_smul_of_tower, hfix]
  rw [prob, hu, norm_postSelect, one_pow]

theorem prob_zMinus_apply (v : Space) : prob zMinus v = ‖v 1‖ ^ 2 := by
  simp [prob, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- A Z measurement alone cannot detect the sign of the angular frequency. -/
theorem prob_zMinus_psi (ω t : ℝ) :
    prob zMinus (psi ω t) = Real.sin (ω * t / 2) ^ 2 := by
  rw [prob_zMinus_apply, psi_snd]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem prob_zMinus_psi_cos (ω t : ℝ) :
    prob zMinus (psi ω t) = (1 - Real.cos (ω * t)) / 2 := by
  rw [prob_zMinus_psi, Real.sin_sq, Real.cos_sq, show 2 * (ω * t / 2) = ω * t by ring]
  ring

/-- A Y measurement on another copy is sensitive to the relative phase. -/
theorem prob_yPlus_psi (ω t : ℝ) :
    prob yPlus (psi ω t) = (1 - Real.sin (ω * t)) / 2 := by
  have hdouble := Real.sin_two_mul (ω * t / 2)
  rw [show 2 * (ω * t / 2) = ω * t by ring] at hdouble
  calc
    _ = (Real.cos (ω * t / 2) ^ 2 + Real.sin (ω * t / 2) ^ 2 -
        2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2)) / 2 := by
      rw [prob, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, yPlus_zero, yPlus_one,
        psi_fst, psi_snd, Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply, -Complex.ofReal_sin, -Complex.ofReal_cos, -Real.cos_sq_add_sin_sq]
      ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, hdouble]

/-- With reversed precession, the Y asymmetry changes sign and the Z statistics agree. -/
theorem reverse_probabilities (ω t : ℝ) :
    prob zMinus (psi (-ω) t) = Real.sin (ω * t / 2) ^ 2 ∧
      prob yPlus (psi (-ω) t) = (1 + Real.sin (ω * t)) / 2 := by
  simp [prob_zMinus_psi, prob_yPlus_psi, neg_mul, neg_div]

private theorem yPlus_weight_of_first_zero (v : Space) (hv : v 0 = 0) :
    prob yPlus v = ‖v‖ ^ 2 / 2 := by
  rw [prob, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v, Fin.sum_univ_two,
    Fin.sum_univ_two, yPlus_zero, yPlus_one, hv]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The joint probability is meaningful even if the first outcome is impossible. -/
theorem joint_zMinus_yPlus (v : Space) :
    prob yPlus (zMinus v) = prob zMinus v / 2 :=
  yPlus_weight_of_first_zero _ (zMinus_zero v)

/-- Y is unbiased on the post-measurement state selected by a negative Z result. -/
theorem prob_yPlus_after_zMinus (v : Space) (h : 0 < prob zMinus v) :
    prob yPlus (postSelect zMinus v h) = 1 / 2 := by
  have hz : postSelect zMinus v h 0 = 0 := by simp [postSelect]
  rw [yPlus_weight_of_first_zero _ hz, norm_postSelect, one_pow]

/-! ## Exact checks -/

theorem initial_outcomes : prob zMinus initial = 0 ∧ prob yPlus initial = 1 / 2 := by
  simpa only [psi_zero, mul_zero, zero_div, Real.sin_zero, sq, sub_zero] using
    And.intro (prob_zMinus_psi 0 0) (prob_yPlus_psi 0 0)

/-- At a quarter turn, +Y distinguishes a forward rotation from the reverse. -/
theorem quarter_turn (ω t : ℝ) (h : ω * t = Real.pi / 2) :
    prob zMinus (psi ω t) = 1 / 2 ∧ prob yPlus (psi ω t) = 0 := by
  simp [prob_zMinus_psi_cos, prob_yPlus_psi, h]

/-- Inserting a selective negative Z measurement changes the subsequent Y statistics. -/
theorem quarter_turn_sequential (ω t : ℝ) (h : ω * t = Real.pi / 2) :
    prob yPlus (zMinus (psi ω t)) = 1 / 4 ∧
      ∃ hp : 0 < prob zMinus (psi ω t),
        prob yPlus (postSelect zMinus (psi ω t) hp) = 1 / 2 := by
  have hz := (quarter_turn ω t h).1
  constructor
  · rw [joint_zMinus_yPlus, hz]
    norm_num
  · have hp : 0 < prob zMinus (psi ω t) := by rw [hz]; norm_num
    exact ⟨hp, prob_yPlus_after_zMinus _ hp⟩

theorem reverse_quarter_turn (ω t : ℝ) (h : ω * t = Real.pi / 2) :
    prob zMinus (psi (-ω) t) = 1 / 2 ∧ prob yPlus (psi (-ω) t) = 1 := by
  rw [prob_zMinus_psi_cos, prob_yPlus_psi, neg_mul, h, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

theorem half_turn (ω t : ℝ) (h : ω * t = Real.pi) :
    prob zMinus (psi ω t) = 1 ∧ prob yPlus (psi ω t) = 1 / 2 := by
  rw [prob_zMinus_psi_cos, prob_yPlus_psi, h, Real.cos_pi, Real.sin_pi]
  norm_num

end QM.Spin
end
