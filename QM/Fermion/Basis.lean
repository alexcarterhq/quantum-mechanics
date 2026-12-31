module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QM.Projection

/-!
# Occupation basis of a finite fermionic Fock space

A configuration is a finite subset of occupied modes. A linear order on
the modes fixes the phase convention for each basis ket. The sign incurred
when changing mode i is the parity of the occupied modes that precede i.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open Finset

variable {ι : Type*} [LinearOrder ι]

def filled (i : ι) (s : Finset ι) : Bool := decide (i ∈ s)

def toggle (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_mem {i : ι} {s : Finset ι} (hi : i ∈ s) : toggle i s = s.erase i :=
  ite_eq_left hi

theorem toggle_notMem {i : ι} {s : Finset ι} (hi : i ∉ s) : toggle i s = insert i s :=
  ite_eq_right hi

@[simp] theorem mem_toggle_same (i : ι) (s : Finset ι) : i ∈ toggle i s ↔ i ∉ s := by
  by_cases hi : i ∈ s <;> simp [toggle, hi]

theorem mem_toggle_other {i j : ι} (h : i ≠ j) (s : Finset ι) :
    i ∈ toggle j s ↔ i ∈ s := by
  by_cases hj : j ∈ s <;> simp [toggle, hj, h]

@[simp] theorem toggle_twice (i : ι) (s : Finset ι) : toggle i (toggle i s) = s := by
  by_cases h : i ∈ s
  · rw [toggle_mem h, toggle_notMem (notMem_erase _ _), insert_erase h]
  · rw [toggle_notMem h, toggle_mem (mem_insert_self _ _), erase_insert h]

theorem toggle_commute (i j : ι) (s : Finset ι) : toggle i (toggle j s) = toggle j (toggle i s) := by
  ext k
  by_cases hi : k = i
  · subst k
    by_cases hj : i = j
    · rw [hj]
    · simp [mem_toggle_other hj]
  · by_cases hj : k = j
    · subst k
      simp [mem_toggle_other hi]
    · simp [mem_toggle_other hi, mem_toggle_other hj]

@[simp] theorem filled_toggle (i : ι) (s : Finset ι) :
    filled i (toggle i s) = !(filled i s) := by simp [filled]

theorem filled_toggle_other {i j : ι} (h : i ≠ j) (s : Finset ι) :
    filled i (toggle j s) = filled i s := by simp [filled, mem_toggle_other h]

def sign (i : ι) (s : Finset ι) : ℂ := (-1 : ℂ) ^ (s.filter (· < i)).card

@[simp] theorem sign_empty (i : ι) : sign i ∅ = 1 := by simp [sign]

@[simp] theorem sign_real (i : ι) (s : Finset ι) : star (sign i s) = sign i s := by
  simp [sign]

@[simp] theorem sign_square (i : ι) (s : Finset ι) : sign i s * sign i s = 1 := by
  rw [sign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

@[simp] theorem sign_norm (i : ι) (s : Finset ι) : ‖sign i s‖ = 1 := by simp [sign]

theorem sign_insert {i j : ι} {s : Finset ι} (hj : j ∉ s) :
    sign i (insert j s) = if j < i then -sign i s else sign i s := by
  rw [sign, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hj]), pow_succ, mul_neg_one]
    rfl
  · rfl

theorem sign_toggle (i j : ι) (s : Finset ι) :
    sign i (toggle j s) = if j < i then -sign i s else sign i s := by
  by_cases hj : j ∈ s
  · rw [toggle_mem hj]
    have h := sign_insert (i := i) (notMem_erase j s)
    rw [insert_erase hj] at h
    rw [h]
    split <;> simp_all
  · rw [toggle_notMem hj, sign_insert hj]

@[simp] theorem sign_toggle_same (i : ι) (s : Finset ι) :
    sign i (toggle i s) = sign i s := by simp [sign_toggle]

/-- Exchanging changes of distinct modes reverses the sign, independent
of the occupations of all other modes. -/
theorem exchange_sign {i j : ι} (h : i ≠ j) (s : Finset ι) :
    sign j s * sign i (toggle j s) = -(sign i s * sign j (toggle i s)) := by
  rcases h.lt_or_gt with h | h <;> simp [sign_toggle, h, h.not_gt, mul_comm]

abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (Finset ι)

abbrev Op (ι : Type*) [Fintype ι] := Space ι →L[ℂ] Space ι

variable [Fintype ι]

theorem dimension (ι : Type*) [Fintype ι] : Module.finrank ℂ (Space ι) = 2 ^ Fintype.card ι := by
  rw [finrank_euclideanSpace, Fintype.card_finset]

def ket (s : Finset ι) : Space ι := EuclideanSpace.single s 1

def vacuum (ι : Type*) [Fintype ι] [LinearOrder ι] : Space ι := ket ∅

theorem ket_apply (s t : Finset ι) : ket s t = if t = s then 1 else 0 := by
  simp [ket, PiLp.single_apply]

@[simp] theorem norm_ket (s : Finset ι) : ‖ket s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, ket_apply, apply_ite]

theorem ket_ne_zero (s : Finset ι) : ket s ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem ket_orthonormal : Orthonormal ℂ (ket (ι := ι)) := by
  have h : ket (ι := ι) = ⇑(EuclideanSpace.basisFun (Finset ι) ℂ) :=
    funext fun s => (EuclideanSpace.basisFun_apply _ _ s).symm
  rw [h]
  exact (EuclideanSpace.basisFun (Finset ι) ℂ).orthonormal

theorem op_ext {A B : Op ι} (h : ∀ s, A (ket s) = B (ket s)) : A = B := by
  have he : A.toLinearMap = B.toLinearMap := by
    apply (EuclideanSpace.basisFun (Finset ι) ℂ).toBasis.ext
    intro s
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact h s
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v

theorem matrix_ket (M : Matrix (Finset ι) (Finset ι) ℂ) (s t : Finset ι) :
    (Matrix.toEuclideanCLM (n := Finset ι) (𝕜 := ℂ)) M (ket s) t = M t s := by
  change M.mulVec (Pi.single s 1) t = _
  rw [Matrix.mulVec_single_one]
  rfl

end QM.Fermion
end
