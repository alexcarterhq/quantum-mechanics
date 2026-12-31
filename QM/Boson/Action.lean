module

public import QM.Boson.OneBody
import Mathlib.Tactic.Positivity

/-!
# The second-quantized operator on the domain of total number

Every transfer aᵢ†aⱼ acts on D(N), with norm bounded by ‖Nψ‖. Thus
the finite sum is the actual operator action there. The maximal domain
can be larger, as happens when the one-body matrix is zero.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- For finitely many modes the common domain of the mode-number
operators is exactly the domain of total number. -/
theorem number_domain_iff_modes (x : Space ι) :
    x ∈ (number ι).domain ↔ ∀ i, x ∈ (modeNumber i).domain := by
  refine ⟨fun hx i => number_domain_le_mode i hx, fun h => ?_⟩
  rw [number_domain]
  have hs := summable_sum (s := Finset.univ) (f := fun i n => (n i : ℝ) ^ 2 * ‖x n‖ ^ 2)
    (fun i _ => (modeNumber_domain i x).mp (h i))
  refine (hs.mul_left (Fintype.card ι : ℝ)).of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1 : ℝ)) (fun i => (n i : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [grade, Nat.cast_sum, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcs (sq_nonneg _)

theorem number_second_moment (x : (number ι).domain) :
    HasSum (fun n => (grade n : ℝ) ^ 2 * ‖x.val n‖ ^ 2) (‖number ι x‖ ^ 2) := by
  simpa only [number_apply, norm_mul, mul_pow, Complex.norm_natCast] using
    norm_sq_hasSum (number ι x)

variable [DecidableEq ι]

theorem number_domain_le_ann (j : ι) : (number ι).domain ≤ (annihilation j).domain :=
  (number_domain_le_mode j).trans (modeNumber_domain_le j)

private theorem transfer_majorant (i j : ι) (x : (number ι).domain) (n : Occupation ι) :
    ((n i : ℝ) + 1) * ‖annihilation j
      (Submodule.inclusion (number_domain_le_ann j) x) n‖ ^ 2 ≤
      (grade (up j n) : ℝ) ^ 2 * ‖x.val (up j n)‖ ^ 2 := by
  rw [annihilation_apply, norm_mul, mul_pow, root_norm_sq, grade_up,
    Nat.cast_succ, Nat.cast_succ, ← mul_assoc, sq ((grade n : ℝ) + 1)]
  have hi : (n i : ℝ) + 1 ≤ (grade n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr
    (le_grade n i)) le_rfl
  have hj : (n j : ℝ) + 1 ≤ (grade n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr
    (le_grade n j)) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul hi hj (by positivity) (by positivity))
    (sq_nonneg _)

/-- Every matrix term is defined on D(N), even for distinct modes. -/
theorem transfer_domain (i j : ι) :
    (number ι).domain ≤ (creation i ∘ᵣ annihilation j).domain := by
  intro x hx
  rw [LinearPMap.mem_compRestricted_domain_iff]
  refine ⟨number_domain_le_ann j hx, (creation_domain_succ _ _).mpr ?_⟩
  have hs := ((number_domain x).mp hx).comp_injective (up_injective j)
  exact hs.of_nonneg_of_le (fun n => by positivity) (transfer_majorant i j ⟨x, hx⟩)

def transferOnNumber (i j : ι) (x : (number ι).domain) : Space ι :=
  (creation i ∘ᵣ annihilation j) (Submodule.inclusion (transfer_domain i j) x)

theorem transfer_norm_le (i j : ι) (x : (number ι).domain) :
    ‖transferOnNumber i j x‖ ≤ ‖number ι x‖ := by
  have hx := LinearPMap.mem_domain_of_mem_compRestricted_domain
    (Submodule.inclusion (transfer_domain i j) x)
  have hv := creation_norm_hasSum i ⟨_, hx⟩
  have hn := number_second_moment x
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := Summable.tsum_le_tsum_of_inj (up j) (up_injective j) (fun _ _ => by positivity)
    (transfer_majorant i j x) hv.summable hn.summable
  rw [hn.tsum_eq] at h
  exact hv.tsum_eq.symm.trans_le h

theorem dGamma_row (A : Matrix ι ι ℂ) (x : Space ι) (n : Occupation ι) :
    row (dGammaCore Aᴴ) x n = ∑ i, ∑ j, A i j * row (transfer j i) x n := by
  rw [row, dGammaCore_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_conj]
  rw [Finset.sum_comm]
  rfl

theorem dGamma_action_coefficients (A : Matrix ι ι ℂ) (x : (number ι).domain) :
    (⇑(∑ i, ∑ j, A i j • transferOnNumber i j x : Space ι)) = row (dGammaCore Aᴴ) x.val := by
  funext n
  rw [dGamma_row]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (A i j * ·) (product_apply (ann i) (cre j)
    (Submodule.inclusion (transfer_domain i j) x) n)

theorem number_domain_le_dGamma (A : Matrix ι ι ℂ) : (number ι).domain ≤ (dGamma A).domain := by
  intro x hx
  apply (maximal_domain_iff _ x).mpr
  rw [← dGamma_action_coefficients A ⟨x, hx⟩]
  exact lp.memℓp _

theorem dGamma_action (A : Matrix ι ι ℂ) (x : (number ι).domain) :
    dGamma A (Submodule.inclusion (number_domain_le_dGamma A) x) =
      ∑ i, ∑ j, A i j • transferOnNumber i j x := by
  apply lp.ext
  rw [dGamma_action_coefficients]
  exact funext (maximal_apply _ _)

/-- A uniform operator estimate with an explicit matrix-dependent constant. -/
theorem dGamma_norm_le (A : Matrix ι ι ℂ) (x : (number ι).domain) :
    ‖dGamma A (Submodule.inclusion (number_domain_le_dGamma A) x)‖ ≤
      (∑ i, ∑ j, ‖A i j‖) * ‖number ι x‖ := by
  rw [dGamma_action, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (transfer_norm_le i j x) (norm_nonneg _)

end QM.Boson
end
