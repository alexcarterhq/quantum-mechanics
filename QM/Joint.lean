module

public import QM.Composite
public import QM.Experiment
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# Compatibility of measurements

Pairwise commuting effects give a joint POVM by taking products. If one
measurement is sharp, existence of any joint POVM forces commutation
and uniquely fixes every joint effect. The binary form rules out a single
detector with the two prescribed Pauli marginals on every input state.
-/

@[expose] public section
noncomputable section

namespace QM.Joint

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- A positive part dominated by a sharp effect lives entirely in its range.
A positive part dominated by the complementary projection is annihilated. -/
theorem sharp_split {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    [IsProperStar R] {P A B : R} (hp : IsStarProjection P)
    (ha : 0 ≤ A) (ha' : A ≤ P) (hb : 0 ≤ B) (hb' : B ≤ 1 - P) :
    P * (A + B) = A ∧ (A + B) * P = A := by
  obtain ⟨har, hal⟩ := hp.mul_right_and_mul_left_of_nonneg_of_le ha ha'
  obtain ⟨hbr, hbl⟩ := hp.one_sub.mul_right_and_mul_left_of_nonneg_of_le hb hb'
  rw [mul_sub, mul_one] at hbr
  rw [sub_mul, one_mul] at hbl
  have h₁ : B * P = 0 := sub_eq_self.mp hbr
  have h₂ : P * B = 0 := sub_eq_self.mp hbl
  simp [mul_add, add_mul, h₁, h₂, hal, har]

/-- Even allowing four arbitrary positive effects, the two exact marginals
Z− and Y+ on a spin cannot arise from one four-outcome measurement. -/
theorem no_joint_spin :
    ¬ ∃ a b c d : Spin.Op, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      a + b + (c + d) = 1 ∧ a + b = Spin.zMinus ∧ a + c = Spin.yPlus := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, ht, hz, hy⟩
  apply Experiment.incompatible
  have ha' : a ≤ Spin.zMinus := hz ▸ le_add_of_nonneg_right hb
  have hc' : c ≤ 1 - Spin.zMinus := by
    rw [← hz, ← ht, add_sub_cancel_left]
    exact le_add_of_nonneg_right hd
  obtain ⟨h₁, h₂⟩ := sharp_split Spin.isStarProjection_zMinus ha ha' hc hc'
  rw [← hy]
  exact h₁.trans h₂.symm

variable {D X Y : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y]
variable (P : POVM X D) (Q : POVM Y D)

/-- Equality of both operator marginals, independent of the input state. -/
structure Marginals (J : POVM (X × Y) D) : Prop where
  left : ∀ x, ∑ y, (J.mats (x, y)).mat = (P.mats x).mat
  right : ∀ y, ∑ x, (J.mats (x, y)).mat = (Q.mats y).mat

theorem normalized (P : POVM X D) : ∑ x, (P.mats x).mat = 1 := by
  rw [← HermitianMat.mat_finset_sum, P.normalized, HermitianMat.mat_one]

theorem positive (P : POVM X D) (x : X) : 0 ≤ (P.mats x).mat :=
  Matrix.nonneg_iff_posSemidef.mpr (HermitianMat.zero_le_iff.mp (P.nonneg x))

variable (hc : ∀ x y, Commute (P.mats x).mat (Q.mats y).mat)

def effect (M : Matrix D D ℂ) (h : 0 ≤ M) : HermitianMat D ℂ :=
  ⟨M, (Matrix.nonneg_iff_posSemidef.mp h).isHermitian⟩

theorem product_nonneg (x : X) (y : Y) (h : Commute (P.mats x).mat (Q.mats y).mat) :
    0 ≤ (P.mats x).mat * (Q.mats y).mat :=
  Commute.mul_nonneg (positive P x) (positive Q y) h

/-- Construct the joint observable from two commuting POVMs. -/
def product : POVM (X × Y) D where
  mats xy := effect _ (product_nonneg P Q xy.1 xy.2 (hc xy.1 xy.2))
  nonneg xy := HermitianMat.zero_le_iff.mpr (Matrix.nonneg_iff_posSemidef.mp
    (product_nonneg P Q xy.1 xy.2 (hc xy.1 xy.2)))
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change ∑ xy : X × Y, (P.mats xy.1).mat * (Q.mats xy.2).mat = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, normalized, mul_one, normalized]

theorem product_marginals : Marginals P Q (product P Q hc) where
  left x := by
    change ∑ y, (P.mats x).mat * (Q.mats y).mat = _
    rw [← Finset.mul_sum, normalized, mul_one]
  right y := by
    change ∑ x, (P.mats x).mat * (Q.mats y).mat = _
    rw [← Finset.sum_mul, normalized, one_mul]

/-- Normalization and positivity force each outcome of any joint measurement
with a sharp left marginal to equal the product in either order. -/
theorem Marginals.sharp {J : POVM (X × Y) D} (h : Marginals P Q J)
    (x : X) (hp : IsStarProjection (P.mats x).mat) (y : Y) :
    (P.mats x).mat * (Q.mats y).mat = (J.mats (x, y)).mat ∧
      (Q.mats y).mat * (P.mats x).mat = (J.mats (x, y)).mat := by
  classical
  have hle (i : X) : (J.mats (i, y)).mat ≤ (P.mats i).mat := by
    rw [← h.left i]
    exact Finset.single_le_sum (fun j _ => positive J (i, j)) (Finset.mem_univ y)
  let s := Finset.univ.erase x
  have hsum : (P.mats x).mat + ∑ i ∈ s, (P.mats i).mat = 1 :=
    (Finset.add_sum_erase Finset.univ (fun i => (P.mats i).mat) (Finset.mem_univ x)).trans
      (normalized P)
  have hq : (J.mats (x, y)).mat + ∑ i ∈ s, (J.mats (i, y)).mat = (Q.mats y).mat :=
    (Finset.add_sum_erase Finset.univ (fun i => (J.mats (i, y)).mat) (Finset.mem_univ x)).trans
      (h.right y)
  have hr : (∑ i ∈ s, (J.mats (i, y)).mat) ≤ 1 - (P.mats x).mat := by
    rw [← hsum, add_sub_cancel_left]
    exact Finset.sum_le_sum fun i _ => hle i
  rw [← hq]
  exact sharp_split hp (positive J _) (hle x) (Finset.sum_nonneg fun i _ => positive J (i, y)) hr

theorem jointly_measurable_iff (hp : ∀ x, IsStarProjection (P.mats x).mat) :
    (∃ J, Marginals P Q J) ↔ ∀ x y, Commute (P.mats x).mat (Q.mats y).mat := by
  constructor
  · rintro ⟨J, h⟩ x y
    obtain ⟨h₁, h₂⟩ := h.sharp P Q x (hp x) y
    exact h₁.trans h₂.symm
  · exact fun h => ⟨product P Q h, product_marginals P Q h⟩

theorem Marginals.born {J : POVM (X × Y) D} (h : Marginals P Q J) (ρ : MState D) :
    (∀ x, ∑ y, (J.measure ρ (x, y) : ℝ) = (P.measure ρ x : ℝ)) ∧
    (∀ y, ∑ x, (J.measure ρ (x, y) : ℝ) = (Q.measure ρ y : ℝ)) := by
  constructor
  · intro x
    simp_rw [Composite.born, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, h.left x]
  · intro y
    simp_rw [Composite.born, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, h.right y]

end QM.Joint
