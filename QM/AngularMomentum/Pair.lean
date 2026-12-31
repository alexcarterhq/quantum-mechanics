module

public import QM.AngularMomentum.Addition
public import QM.Bell
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The singlet and triplet of two spin halves

The algebraic coupled representation is transported into the same four complex
amplitudes used for the Bell experiment. Total J² is the identity plus exchange.
Its projectors split antiparallel spins equally between the two channels.
-/

@[expose] public section
noncomputable section
namespace QM.AngularMomentum.TwoHalves

open PhyslibAlpha.Sl2
open StandardSl2Module
open scoped TensorProduct Kronecker

/-- Product state in the two spin-½ modules. Zero labels ↑ and one labels ↓. -/
def product (i j : ℕ) : Pair 1 1 := vNat 1 i ⊗ₜ[ℂ] vNat 1 j

theorem string_up : stringVec (K := ℂ) 1 1 0 0 = product 0 0 := by
  simp [stringVec, hwVec, cgCoeff, product]

theorem string_middle : stringVec (K := ℂ) 1 1 0 1 = product 1 0 + product 0 1 := by
  rw [← tensorF_stringVec (K := ℂ) (m := 1) (n := 1) 0 0, string_up]
  simp [product, tensorF, diagEnd_tmul, ρF_vNat]

theorem string_down :
    stringVec (K := ℂ) 1 1 0 2 = product 1 1 + product 1 1 := by
  rw [← tensorF_stringVec (K := ℂ) (m := 1) (n := 1) 0 1, string_middle]
  simp [product, tensorF, diagEnd_tmul, ρF_vNat, vNat_of_lt (by decide : 1 < 2)]

theorem string_singlet : stringVec (K := ℂ) 1 1 1 0 = product 0 1 - product 1 0 := by
  norm_num [stringVec, hwVec, cgCoeff, product, Finset.sum_range_succ, sub_eq_add_neg]
  exact congrArg (fun x : StandardSl2Module ℂ 1 => x ⊗ₜ[ℂ] vNat 1 0)
    (neg_one_smul ℂ (vNat (K := ℂ) 1 1))

/-- The two-body Casimir has an elementary expression in terms of exchange. -/
theorem coupled_Jsq_exchange (x : Pair 1 1) :
    (coupled 1 1).Jsq x =
      x + TensorProduct.comm ℂ (StandardSl2Module ℂ 1) (StandardSl2Module ℂ 1) x := by
  have h : 0 < (1 : ℕ) + 1 := by decide
  have he : (coupled 1 1).Jsq = 1 +
      (TensorProduct.comm ℂ (StandardSl2Module ℂ 1) (StandardSl2Module ℂ 1)).toLinearMap := by
    apply (tensorStringBasis (K := ℂ) h).ext
    intro i
    rw [coupled_basis_Jsq, tensorStringBasis_apply, LinearMap.add_apply, one_apply_eq_self]
    have hk : i.1.val < 2 := i.1.isLt
    have hl : i.2.val < 2 - 2 * i.1.val + 1 := i.2.isLt
    have hc : (i.2.val = 0 ∧ i.1.val = 0) ∨ (i.2.val = 1 ∧ i.1.val = 0) ∨
        (i.2.val = 2 ∧ i.1.val = 0) ∨ (i.2.val = 0 ∧ i.1.val = 1) := by omega
    unfold twiceTotal
    rcases hc with ⟨hl, hk⟩ | ⟨hl, hk⟩ | ⟨hl, hk⟩ | ⟨hl, hk⟩ <;>
      rw [hl, hk] <;>
      norm_num [casimir, spin, string_up, string_middle, string_down, string_singlet,
        product, two_smul]
    abel
  rw [he, LinearMap.add_apply, one_apply_eq_self]
  rfl

/-- Tensor coefficients in the ordered joint z basis. -/
def coordinates : Pair 1 1 →ₗ[ℂ] Bell.Space where
  toFun x := WithLp.toLp 2 fun p : Bell.BasisIndex => tensorCoord 1 1 p.1 p.2 x
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp

theorem coordinates_apply (x : Pair 1 1) (p : Bell.BasisIndex) :
    coordinates x p = tensorCoord 1 1 p.1 p.2 x := rfl

theorem coordinates_product (i j : ℕ) (p : Bell.BasisIndex) :
    coordinates (product i j) p =
      (if p.1.val = i then 1 else 0) * (if p.2.val = j then 1 else 0) := by
  rw [coordinates_apply, product, tensorCoord_tmul, vNat_apply, vNat_apply]

theorem coordinates_surjective : Function.Surjective coordinates := by
  intro v
  refine ⟨v (0, 0) • product 0 0 + v (0, 1) • product 0 1 +
    v (1, 0) • product 1 0 + v (1, 1) • product 1 1, ?_⟩
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [coordinates_product]

theorem coordinates_injective : Function.Injective coordinates := by
  have hr : Module.finrank ℂ (Pair 1 1) = Module.finrank ℂ Bell.Space := by
    rw [finrank_standardSl2Module_tensor, finrank_euclideanSpace]
    simp [Bell.BasisIndex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr coordinates_surjective

/-- Exchange the two tensor factors in the amplitude representation. -/
def exchange : Bell.Space →L[ℂ] Bell.Space :=
  (Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ))
    (Matrix.of fun i j : Bell.BasisIndex => if i.swap = j then (1 : ℂ) else 0)

theorem exchange_apply (v : Bell.Space) (i : Bell.BasisIndex) : exchange v i = v i.swap := by
  let M : Bell.Joint := fun i j => if i.swap = j then 1 else 0
  change M.mulVec v.ofLp i = _
  simp [M, Matrix.mulVec, dotProduct, ite_mul]

theorem exchange_selfAdjoint : IsSelfAdjoint exchange := by
  unfold exchange
  apply IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ))
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  have he : j.swap = i ↔ i.swap = j := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h.symm
  simp [Matrix.conjTranspose_apply, he]

theorem exchange_square : exchange * exchange = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [mul_apply_eq_comp, exchange_apply]

theorem coordinates_exchange (x : Pair 1 1) :
    coordinates (TensorProduct.comm ℂ (StandardSl2Module ℂ 1) (StandardSl2Module ℂ 1) x) =
      exchange (coordinates x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    apply PiLp.ext
    rintro ⟨i, j⟩
    rw [TensorProduct.comm_tmul, exchange_apply, coordinates_apply, coordinates_apply]
    simp [tensorCoord_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Project onto the symmetric spin-one space. -/
def tripletTest : Bell.Space →L[ℂ] Bell.Space := (1 / 2 : ℂ) • (1 + exchange)

/-- Project onto the antisymmetric spin-zero space. -/
def singletTest : Bell.Space →L[ℂ] Bell.Space := 1 - tripletTest

theorem tripletTest_apply (v : Bell.Space) (i : Bell.BasisIndex) :
    tripletTest v i = (v i + v i.swap) / 2 := by
  simp [tripletTest, exchange_apply]
  ring

theorem singletTest_apply (v : Bell.Space) (i : Bell.BasisIndex) :
    singletTest v i = (v i - v i.swap) / 2 := by
  simp [singletTest, tripletTest_apply]
  ring

theorem tripletTest_projection : IsStarProjection tripletTest := by
  rw [isStarProjection_iff']
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [mul_apply_eq_comp, tripletTest_apply]
    ring
  · rw [tripletTest, star_smul, ContinuousLinearMap.star_eq_adjoint, map_add,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_one, exchange_selfAdjoint.star_eq]
    simp

theorem singletTest_projection : IsStarProjection singletTest := tripletTest_projection.one_sub

theorem tests_complete : singletTest + tripletTest = 1 := sub_add_cancel _ _

theorem tests_orthogonal : singletTest * tripletTest = 0 :=
  tripletTest_projection.one_sub_mul_self

/-- The projectors are the spectral projections of Physlib's coupled J². -/
theorem coordinates_total_squared (x : Pair 1 1) :
    coordinates ((coupled 1 1).Jsq x) = (2 : ℂ) • tripletTest (coordinates x) := by
  rw [coupled_Jsq_exchange, map_add, coordinates_exchange]
  apply PiLp.ext
  intro i
  simp [exchange_apply, tripletTest_apply]
  ring

/-! ## Normalized vectors and measurement probabilities -/

/-- Triplet with magnetic number zero, (|↑↓⟩+|↓↑⟩)/√2. -/
def tripletZero : Bell.Space := WithLp.toLp 2 fun p : Bell.BasisIndex =>
  if p.1 = p.2 then 0 else (Bell.r : ℂ)

theorem norm_tripletZero : ‖tripletZero‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
    tripletZero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Bell.r_sq]
  norm_num

/-- The antisymmetric string has exactly the phase of the singlet used for CHSH. -/
theorem singlet_coordinates :
    coordinates ((Bell.r : ℂ) • stringVec 1 1 1 0) = Bell.singlet := by
  rw [string_singlet, map_smul, map_sub]
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [Bell.singlet, coordinates_product, PiLp.toLp_apply]

theorem tripletZero_coordinates :
    coordinates ((Bell.r : ℂ) • stringVec 1 1 0 1) = tripletZero := by
  rw [string_middle, map_smul, map_add]
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tripletZero, coordinates_product, PiLp.toLp_apply]

theorem singlet_fixed : singletTest Bell.singlet = Bell.singlet := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [singletTest_apply, Bell.singlet, PiLp.toLp_apply]
  ring

theorem tripletZero_fixed : tripletTest tripletZero = tripletZero := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tripletTest_apply, tripletZero, PiLp.toLp_apply]

theorem singlet_weight (v : Bell.Space) :
    ‖singletTest v‖ ^ 2 = ‖v (0, 1) - v (1, 0)‖ ^ 2 / 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, singletTest_apply,
    norm_sub_rev (v (1, 0)) (v (0, 1))]
  ring

theorem triplet_weight (v : Bell.Space) :
    ‖tripletTest v‖ ^ 2 =
      ‖v (0, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2 + ‖v (0, 1) + v (1, 0)‖ ^ 2 / 2 := by
  have hadd (x : ℂ) : (x + x) / 2 = x := by ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tripletTest_apply, Prod.swap_prod_mk, hadd]
  simp [add_comm (v (1, 0)) (v (0, 1))]
  ring

theorem weight_partition (v : Bell.Space) :
    ‖singletTest v‖ ^ 2 + ‖tripletTest v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [singlet_weight, triplet_weight, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  linarith [parallelogram_law_with_norm ℂ (v (0, 1)) (v (1, 0))]

theorem singlet_certain : ‖singletTest Bell.singlet‖ ^ 2 = 1 := by
  rw [singlet_fixed, Bell.norm_singlet, one_pow]

theorem triplet_certain : ‖tripletTest tripletZero‖ ^ 2 = 1 := by
  rw [tripletZero_fixed, norm_tripletZero, one_pow]

/-- The product |↑↓⟩ has equal singlet and triplet weights, even though its
total magnetic number is sharp. -/
theorem antiparallel :
    (coupled 1 1).Jz (product 0 1) = 0 ∧
    ‖coordinates (product 0 1)‖ = 1 ∧
    ‖singletTest (coordinates (product 0 1))‖ ^ 2 = 1 / 2 ∧
    ‖tripletTest (coordinates (product 0 1))‖ ^ 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coupled_Jz, LinearMap.smul_apply, product, tensorH_tmul_vNat]
    norm_num
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, coordinates_product]
  · simp [singlet_weight, coordinates_product]
  · simp [triplet_weight, coordinates_product]

theorem parallel :
    ‖singletTest (coordinates (product 0 0))‖ ^ 2 = 0 ∧
    ‖tripletTest (coordinates (product 0 0))‖ ^ 2 = 1 := by
  simp [singlet_weight, triplet_weight, coordinates_product]

/-- The spin-spin coupling S₁·S₂ follows from (J²−S₁²−S₂²)/2 in ℏ=1 units. -/
def spinCoupling : Bell.Space →L[ℂ] Bell.Space :=
  tripletTest - (3 / 4 : ℂ) • (1 : Bell.Space →L[ℂ] Bell.Space)

theorem spinDot_coordinates (x : Pair 1 1) :
    coordinates (spinDot 1 1 x) = spinCoupling (coordinates x) := by
  have h := coordinates_total_squared x
  have hc : (casimir 1 : ℂ) + (casimir 1 : ℂ) = 3 / 2 := by norm_num [casimir, spin]
  rw [coupled_Jsq_dot, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.smul_apply, hc, map_add, map_smul, map_smul] at h
  change _ = tripletTest (coordinates x) - (3 / 4 : ℂ) • coordinates x
  apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
  rw [smul_sub, smul_smul, show (2 : ℂ) * (3 / 4) = 3 / 2 by norm_num, eq_sub_iff_add_eq,
    add_comm]
  exact h

theorem coupling_singlet : spinCoupling Bell.singlet = (-3 / 4 : ℂ) • Bell.singlet := by
  have h : tripletTest Bell.singlet = 0 := by
    have he := singlet_fixed
    simpa [singletTest] using he
  simp [spinCoupling, h, neg_div]

theorem coupling_triplet : spinCoupling tripletZero = (1 / 4 : ℂ) • tripletZero := by
  change tripletTest tripletZero - (3 / 4 : ℂ) • tripletZero = _
  rw [tripletZero_fixed]
  calc
    _ = ((1 : ℂ) - 3 / 4) • tripletZero := by rw [sub_smul, one_smul]
    _ = _ := by norm_num

/-! ## Applying the same rotation to both spins -/

theorem singlet_covariance (U : Bell.Local) :
    (Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ)) (U ⊗ₖ U) Bell.singlet = U.det • Bell.singlet := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  change (U ⊗ₖ U).mulVec Bell.singlet.ofLp (i, j) = _
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Bell.singlet, PiLp.toLp_apply, Matrix.det_fin_two] <;> ring

/-- In particular every common SU(2) rotation fixes the singlet vector. -/
theorem singlet_invariant (U : Bell.Local) (hu : U.det = 1) :
    (Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ)) (U ⊗ₖ U) Bell.singlet = Bell.singlet := by
  rw [singlet_covariance, hu, one_smul]

/-! ## Resolving the first particle's spin disrupts singlet certainty -/

def firstUp : Bell.Space →L[ℂ] Bell.Space :=
  (Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ)) (Bell.event (Bell.alice false) true ⊗ₖ (1 : Bell.Local))

theorem firstUp_projection : IsStarProjection firstUp :=
  (Bell.tensor_projection (Bell.event_projection (Bell.alice false) true)
    (IsStarProjection.one Bell.Local)).map (Matrix.toEuclideanCLM (n := Bell.BasisIndex) (𝕜 := ℂ))

theorem firstUp_singlet :
    firstUp Bell.singlet = (Bell.r : ℂ) • coordinates (product 0 1) := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  change (Bell.event (Bell.alice false) true ⊗ₖ (1 : Bell.Local)).mulVec
    Bell.singlet.ofLp (i, j) = _
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Bell.event, Bell.observable, Bell.alice,
      Bell.sign, Bell.singlet, PiLp.toLp_apply, coordinates_product]
  ring

theorem firstUp_weight : ‖firstUp Bell.singlet‖ ^ 2 = 1 / 2 := by
  rw [firstUp_singlet, norm_smul, antiparallel.2.1, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Bell.r_sq]

/-- The conditional probability of recovering the original singlet is now 1/2. -/
theorem singlet_after_firstUp :
    0 < ‖firstUp Bell.singlet‖ ^ 2 ∧
      ‖singletTest (firstUp Bell.singlet)‖ ^ 2 / ‖firstUp Bell.singlet‖ ^ 2 = 1 / 2 := by
  rw [firstUp_weight]
  constructor
  · norm_num
  · rw [firstUp_singlet, map_smul, norm_smul, mul_pow, antiparallel.2.2.1,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Bell.r_sq]
    norm_num

end QM.AngularMomentum.TwoHalves
end
