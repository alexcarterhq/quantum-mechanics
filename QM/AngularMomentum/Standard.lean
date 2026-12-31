module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.Addition
public import PhyslibAlpha.QuantumMechanics.AngularMomentum.NormalizedBasis
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin j in normalized coordinates

Physlib's algebraic module uses the lowering string vₐ = J₋ᵃv₀.
Its vectors have unequal norms. We rescale that basis over ℂ and represent
the physical amplitudes in Euclidean space. All operators here use ℏ = 1.
-/

@[expose] public section
noncomputable section
namespace QM.AngularMomentum

open PhyslibAlpha.Sl2
open StandardSl2Module AngularMomentumRepresentation

/-- The representation parameter is twice the spin. -/
def spin (n : ℕ) : ℝ := (n : ℝ) / 2

/-- Eigenvalue of J² in the spin n/2 representation. -/
def casimir (n : ℕ) : ℝ := spin n * (spin n + 1)

/-- Physical magnetic number of the a-th level, counting from the top. -/
def magnetic {n : ℕ} (a : Fin (n + 1)) : ℝ := spin n - (a.val : ℝ)

theorem magnetic_injective (n : ℕ) : Function.Injective (@magnetic n) := by
  intro a b h
  have he : (a.val : ℝ) = b.val := by
    unfold magnetic at h
    linarith
  apply Fin.ext
  exact_mod_cast he

theorem magnetic_top (n : ℕ) : magnetic (0 : Fin (n + 1)) = spin n := by
  simp [magnetic]

theorem magnetic_bottom (n : ℕ) : magnetic (Fin.last n) = -spin n := by
  simp [magnetic, spin]
  ring

/-! ## Normalized lowering strings over ℂ -/

/-- Positive length of an unnormalized lowering-string vector, in complex scalars. -/
def scale (n a : ℕ) : ℂ := (Real.sqrt (normSq n a) : ℂ)

/-- Positive transition coefficient connecting neighboring magnetic levels. -/
def ladder (n a : ℕ) : ℝ := Real.sqrt (((a : ℝ) + 1) * ((n : ℝ) - a))

variable {n a : ℕ}

theorem scale_ne_zero (ha : a ≤ n) : scale n a ≠ 0 := by
  have hp : 0 < (normSq n a : ℝ) := by exact_mod_cast normSq_pos ha
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'

theorem scale_succ (n a : ℕ) :
    scale n (a + 1) = scale n a * (ladder n a : ℂ) := by
  rw [scale, sqrt_normSq_succ, Complex.ofReal_mul]
  rfl

private theorem ladder_pos_arg (ha : a < n) : 0 < ((a : ℝ) + 1) * ((n : ℝ) - a) := by
  exact mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (sub_pos.mpr (by exact_mod_cast ha))

theorem ladder_ne_zero (ha : a < n) : (ladder n a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ladder_pos_arg ha)).ne'

theorem ladder_sq (ha : a < n) :
    (ladder n a : ℂ) ^ 2 = ((a : ℂ) + 1) * ((n : ℂ) - a) := by
  rw [← Complex.ofReal_pow, ladder, Real.sq_sqrt (ladder_pos_arg ha).le]
  simp

/-- Complex version of Physlib's normalized basis, zero beyond the finite string. -/
def normalized (n a : ℕ) : StandardSl2Module ℂ n := (scale n a)⁻¹ • vNat n a

theorem normalized_eq_normVec (n a : ℕ) (i : Fin (n + 1)) :
    normalized n a i = (normVec n a i : ℂ) := by
  by_cases hi : i.val = a <;> simp [normalized, scale, normVec, vNat_apply, Pi.smul_apply, hi]

theorem standard_Jm_normalized (ha : a < n) :
    (standard n).Jm (normalized n a) = (ladder n a : ℂ) • normalized n (a + 1) := by
  rw [standard_Jm, normalized, normalized, map_smul, ρF_vNat, smul_smul, scale_succ]
  congr 1
  field_simp [ladder_ne_zero ha, scale_ne_zero ha.le]

theorem standard_Jp_normalized (ha : a < n) :
    (standard n).Jp (normalized n (a + 1)) = (ladder n a : ℂ) • normalized n a := by
  rw [standard_Jp, normalized, normalized, map_smul, ρE_vNat_succ,
    ← ladder_sq ha, smul_smul, smul_smul, scale_succ]
  congr 1
  field_simp [ladder_ne_zero ha, scale_ne_zero ha.le]

theorem standard_Jp_top (n : ℕ) : (standard n).Jp (normalized n 0) = 0 := by
  rw [standard_Jp, normalized, map_smul, ρE_vNat_zero, smul_zero]

theorem standard_Jm_bottom (n : ℕ) : (standard n).Jm (normalized n n) = 0 := by
  rw [standard_Jm, normalized, map_smul, ρF_vNat, vNat_of_lt (Nat.lt_succ_self n), smul_zero]

theorem standard_Jz_vNat (n a : ℕ) :
    (standard n).Jz (vNat n a) = ((n : ℂ) / 2 - a) • vNat n a := by
  rw [standard_Jz, LinearMap.smul_apply, ρH_vNat, smul_smul]
  congr 1
  ring

theorem standard_Jz_normalized (i : Fin (n + 1)) :
    (standard n).Jz (normalized n i.val) = (magnetic i : ℂ) • normalized n i.val := by
  rw [normalized, map_smul, standard_Jz_vNat, smul_comm]
  simp [magnetic, spin]

/-- The Casimir is scalar on the entire module, including the trivial spin zero. -/
theorem standard_Jsq_scalar (n : ℕ) :
    (standard n).Jsq = (casimir n : ℂ) • (1 : Module.End ℂ (StandardSl2Module ℂ n)) := by
  apply linearMap_ext_vNat
  intro l
  rw [Jsq, Jsq_eq_Jp_mul_Jm, standard_Jp, standard_Jm]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    ρF_vNat, ρE_vNat_succ, standard_Jz_vNat, map_smul, LinearMap.smul_apply,
    one_apply_eq_self, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  simp [casimir, spin]
  ring

/-! ## Coordinates in the physical Hilbert space -/

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))
abbrev Op (n : ℕ) := Space n →L[ℂ] Space n

/-- Dividing the physical amplitudes by the lengths of Physlib's basis vectors
converts them to coefficients in the algebraic lowering basis. -/
def toStandard (n : ℕ) : Space n ≃ₗ[ℂ] StandardSl2Module ℂ n where
  toFun ψ i := (scale n i.val)⁻¹ * ψ i
  invFun x := WithLp.toLp 2 fun i => scale n i.val * x i
  left_inv ψ := by
    apply PiLp.ext
    intro i
    simp only [← mul_assoc,
      mul_inv_cancel₀ (scale_ne_zero (Nat.lt_succ_iff.mp i.isLt)), one_mul]
  right_inv x := by
    funext i
    simp only [← mul_assoc,
      inv_mul_cancel₀ (scale_ne_zero (Nat.lt_succ_iff.mp i.isLt)), one_mul]
  map_add' ψ φ := by
    funext i
    simp [PiLp.add_apply, mul_add]
  map_smul' c ψ := by
    funext i
    simp [PiLp.smul_apply, mul_left_comm]

theorem toStandard_apply (ψ : Space n) (i : Fin (n + 1)) :
    toStandard n ψ i = (scale n i.val)⁻¹ * ψ i := rfl

/-- Unit vector at a magnetic level. -/
def ket (a : Fin (n + 1)) : Space n := WithLp.toLp 2 (vNat n a.val)

theorem ket_apply (a i : Fin (n + 1)) : ket a i = if i = a then 1 else 0 := by
  simp [ket, PiLp.toLp_apply, vNat_apply, Fin.ext_iff]

theorem norm_ket (a : Fin (n + 1)) : ‖ket a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, ket_apply, apply_ite]

theorem toStandard_ket (a : Fin (n + 1)) : toStandard n (ket a) = normalized n a.val := by
  funext i
  rw [toStandard_apply, ket_apply, normalized, Pi.smul_apply, smul_eq_mul, vNat_apply]
  by_cases hi : i = a
  · subst i
    simp
  · simp [hi, show i.val ≠ a.val from fun h => hi (Fin.ext h)]

theorem toStandard_Jsq (ψ : Space n) :
    (standard n).Jsq (toStandard n ψ) = toStandard n ((casimir n : ℂ) • ψ) := by
  rw [standard_Jsq_scalar, LinearMap.smul_apply, one_apply_eq_self, map_smul]

/-- In the physical basis Jz is real diagonal, with the positive level first. -/
def spinZ (n : ℕ) : Op n :=
  (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)) (Matrix.diagonal fun i : Fin (n + 1) => (magnetic i : ℂ))

theorem spinZ_apply (ψ : Space n) (i : Fin (n + 1)) :
    spinZ n ψ i = (magnetic i : ℂ) * ψ i :=
  Matrix.mulVec_diagonal (fun i => (magnetic i : ℂ)) ψ.ofLp i

theorem spinZ_selfAdjoint (n : ℕ) : IsSelfAdjoint (spinZ n) := by
  unfold spinZ
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i k
  by_cases h : i = k
  · subst k
    simp
  · simp [h, Ne.symm h]

theorem toStandard_Jz (ψ : Space n) :
    (standard n).Jz (toStandard n ψ) = toStandard n (spinZ n ψ) := by
  funext i
  rw [standard_Jz, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  simp [ρH, toStandard_apply, spinZ_apply, magnetic, spin]
  ring

theorem spinZ_ket (a : Fin (n + 1)) :
    spinZ n (ket a) = (magnetic a : ℂ) • ket a := by
  apply (toStandard n).injective
  rw [← toStandard_Jz, map_smul, toStandard_ket, standard_Jz_normalized]

/-- No other eigenvalues occur. -/
theorem spinZ_spectrum (n : ℕ) (z : ℂ) :
    (∃ ψ : Space n, ψ ≠ 0 ∧ spinZ n ψ = z • ψ) ↔
      ∃ a : Fin (n + 1), z = (magnetic a : ℂ) := by
  constructor
  · rintro ⟨ψ, hn, hz⟩
    have h : ∃ i, ψ i ≠ 0 := by
      by_contra! he
      exact hn (PiLp.ext fun i => he i)
    obtain ⟨i, hi⟩ := h
    have he := congrArg (fun v : Space n => v i) hz
    change spinZ n ψ i = (z • ψ) i at he
    rw [spinZ_apply, PiLp.smul_apply, smul_eq_mul] at he
    exact ⟨i, mul_right_cancel₀ hi he.symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨ket a, ?_, spinZ_ket a⟩
    intro h
    have he := norm_ket a
    simp [h] at he

/-! ## The projective measurement of Jz -/

def projector (a : Fin (n + 1)) : Op n :=
  (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)) (Matrix.diagonal fun i => if i = a then (1 : ℂ) else 0)

theorem projector_apply (a : Fin (n + 1)) (ψ : Space n) (i : Fin (n + 1)) :
    projector a ψ i = if i = a then ψ i else 0 := by
  change (Matrix.diagonal (fun k => if k = a then (1 : ℂ) else 0)).mulVec ψ.ofLp i = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : i = a <;> simp [h]

theorem projector_mul (a b : Fin (n + 1)) :
    projector a * projector b = if a = b then projector a else 0 := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply PiLp.ext
  intro i
  rw [mul_apply_eq_comp, projector_apply, projector_apply]
  by_cases h : a = b
  · subst b
    by_cases hi : i = a <;> simp [projector_apply, hi]
  · by_cases hi : i = a
    · subst i
      simp [h]
    · simp [h, hi]

theorem projector_isStarProjection (a : Fin (n + 1)) : IsStarProjection (projector a) := by
  rw [isStarProjection_iff', projector_mul, ite_eq_left rfl]
  refine ⟨rfl, ?_⟩
  change IsSelfAdjoint (projector a)
  unfold projector
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i k
  by_cases h : i = k
  · subst k
    by_cases hi : i = a <;> simp [hi]
  · simp [h, Ne.symm h]

theorem projector_sum (n : ℕ) : ∑ a : Fin (n + 1), projector a = 1 := by
  unfold projector
  rw [← map_sum, ← map_one (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ))]
  congr 1
  apply Matrix.ext
  intro i k
  by_cases h : i = k
  · subst k
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

theorem spinZ_spectral (n : ℕ) :
    spinZ n = ∑ a : Fin (n + 1), (magnetic a : ℂ) • projector a := by
  unfold spinZ projector
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  apply Matrix.ext
  intro i k
  by_cases h : i = k
  · subst k
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

theorem spinZ_projector (a : Fin (n + 1)) (ψ : Space n) :
    spinZ n (projector a ψ) = (magnetic a : ℂ) • projector a ψ := by
  apply PiLp.ext
  intro i
  by_cases h : i = a
  · subst i
    simp [spinZ_apply]
  · simp [spinZ_apply, projector_apply, h]

/-- The ideal Stern–Gerlach weight of each magnetic level. -/
def weight (a : Fin (n + 1)) (ψ : Space n) : ℝ := ‖projector a ψ‖ ^ 2

theorem weight_eq (a : Fin (n + 1)) (ψ : Space n) : weight a ψ = ‖ψ a‖ ^ 2 := by
  simp [weight, EuclideanSpace.norm_sq_eq, projector_apply, apply_ite]

theorem weight_nonneg (a : Fin (n + 1)) (ψ : Space n) : 0 ≤ weight a ψ :=
  sq_nonneg _

theorem weight_sum (ψ : Space n) (h : ‖ψ‖ = 1) : ∑ a, weight a ψ = 1 := by
  simp_rw [weight_eq]
  rw [← EuclideanSpace.norm_sq_eq, h, one_pow]

theorem weight_ket (a b : Fin (n + 1)) :
    weight a (ket b) = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [weight_eq, ket_apply, h]

/-- The joint weight of successive measurements vanishes for different levels. -/
theorem repeat_weight (a b : Fin (n + 1)) (ψ : Space n) :
    weight b (projector a ψ) = if b = a then weight a ψ else 0 := by
  by_cases h : b = a <;> simp [weight_eq, projector_apply, h]

end QM.AngularMomentum
end
