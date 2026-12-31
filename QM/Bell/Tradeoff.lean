module

public import QM.Bell
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two CHSH scores for one table of correlations

The second score reverses the two diagonal signs. The deficit from the
quantum disk is a sum of two squared norms. At an optimal score, this
fixes the action of each observer's settings on the prepared state.

See Christensen et al., Phys. Rev. X 5, 041052 (2015), Eq. (A5).
-/

@[expose] public section
noncomputable section
namespace QM.Bell
open scoped InnerProductSpace

def alternate (E : Bool → Bool → ℝ) : ℝ :=
  -E false false + E false true + E true false + E true true

private def diag (E : Bool → Bool → ℝ) : ℝ := E false false - E true true
private def off (E : Bool → Bool → ℝ) : ℝ := E false true + E true false

section Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (a b : Bool → V) (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1)

include ha hb in
/-- A sum of squares for arbitrary real coefficients. -/
theorem score_squares (d e : ℝ) :
    ‖(2 : ℝ) • a false - (d • b false + e • b true)‖ ^ 2 +
    ‖(2 : ℝ) • a true - (e • b false - d • b true)‖ ^ 2 =
    8 - 4 * (d * (⟪a false, b false⟫_ℝ - ⟪a true, b true⟫_ℝ) +
      e * (⟪a false, b true⟫_ℝ + ⟪a true, b false⟫_ℝ)) + 2 * (d ^ 2 + e ^ 2) := by
  simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, inner_sub_right,
    inner_add_right, real_inner_smul_right, norm_smul, ha, hb, mul_one, Real.norm_eq_abs, sq_abs]
  ring

include ha hb in
theorem vector_tradeoff :
    chsh (fun i j => ⟪a i, b j⟫_ℝ) ^ 2 + alternate (fun i j => ⟪a i, b j⟫_ℝ) ^ 2 ≤ 8 := by
  let E := fun i j => ⟪a i, b j⟫_ℝ
  have hp := score_squares a b ha hb (diag E) (off E)
  have h : 0 ≤ 8 - 4 * (diag E * diag E + off E * off E) + 2 * (diag E ^ 2 + off E ^ 2) :=
    hp ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold chsh alternate
  simp only [diag, off, E] at h
  linarith

include ha hb in
theorem maximal_vectors (h : chsh (fun i j => ⟪a i, b j⟫_ℝ) = 2 * Real.sqrt 2) :
    Real.sqrt 2 • a false = b false + b true ∧
    Real.sqrt 2 • a true = b false - b true := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hz := score_squares a b ha hb (Real.sqrt 2) (Real.sqrt 2)
  rw [← mul_add, show ⟪a false, b false⟫_ℝ - ⟪a true, b true⟫_ℝ +
      (⟪a false, b true⟫_ℝ + ⟪a true, b false⟫_ℝ) = 2 * Real.sqrt 2 by
        unfold chsh at h; linarith] at hz
  have he : 8 - 4 * (Real.sqrt 2 * (2 * Real.sqrt 2)) +
      2 * (Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2) = 0 := by linarith
  rw [he, ← smul_add, ← smul_sub] at hz
  have cancel (v y : V) (h : (2 : ℝ) • v = Real.sqrt 2 • y) :
      Real.sqrt 2 • v = y := by
    have hpos : 0 < Real.sqrt 2 := by positivity
    apply smul_right_injective V hpos.ne'
    dsimp only
    rw [smul_smul, ← sq, hr, h]
  obtain ⟨hs, ht⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hz
  exact ⟨cancel _ _ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))),
         cancel _ _ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht)))⟩

end Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

variable (v : H) (hv : ‖v‖ = 1) (A B : Bool → H →L[ℂ] H)
variable (ha : ∀ i, IsDichotomic (A i)) (hb : ∀ j, IsDichotomic (B j))

/-- Real correlator for local dichotomic measurements. -/
def table : Bool → Bool → ℝ := fun i j => (⟪v, A i (B j v)⟫_ℂ).re

include ha in
theorem table_eq : table v A B = fun i j => ⟪A i v, B j v⟫_ℝ := by
  funext i j
  have e := ContinuousLinearMap.adjoint_inner_right (A i) v (B j v)
  rw [← ContinuousLinearMap.star_eq_adjoint, (ha i).1.star_eq] at e
  unfold table
  rw [e]
  rfl

include hv ha hb in
theorem tradeoff :
    chsh (table v A B) ^ 2 + alternate (table v A B) ^ 2 ≤ 8 := by
  rw [table_eq v A B ha]
  exact vector_tradeoff (fun i => A i v) (fun j => B j v)
    (fun i => (dichotomic_norm (ha i) v).trans hv)
    (fun j => (dichotomic_norm (hb j) v).trans hv)

include hv ha hb in
theorem equality_actions (h : chsh (table v A B) = 2 * Real.sqrt 2) :
    Real.sqrt 2 • A false v = B false v + B true v ∧
    Real.sqrt 2 • A true v = B false v - B true v := by
  rw [table_eq v A B ha] at h
  exact maximal_vectors (fun i => A i v) (fun j => B j v)
    (fun i => (dichotomic_norm (ha i) v).trans hv)
    (fun j => (dichotomic_norm (hb j) v).trans hv) h

include hv ha hb in
theorem equality_alternate_zero (h : |chsh (table v A B)| = 2 * Real.sqrt 2) :
    alternate (table v A B) = 0 := by
  have he := congrArg (fun x : ℝ => x ^ 2) h
  simp only [sq_abs, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at he
  have h' := tradeoff v hv A B ha hb
  exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (alternate (table v A B))])

include hv ha hb in
/-- At the positive optimum the two Bob observables anticommute on the state.
The proof uses only cross-party commutation and the involution laws. -/
theorem equality_anticommutes_right (hc : ∀ i j, Commute (A i) (B j))
    (h : chsh (table v A B) = 2 * Real.sqrt 2) :
    B false (B true v) + B true (B false v) = 0 := by
  let S := B false + B true
  have hs : S v = ((Real.sqrt 2 : ℝ) : ℂ) • A false v := by
    rw [Complex.coe_smul, (equality_actions v hv A B ha hb h).1]
    rfl
  have hc' : Commute S (A false) := ((hc false false).add_right (hc false true)).symm
  have hap : A false (A false v) = v := DFunLike.congr_fun (ha false).2 v
  have hbp (i) : B i (B i v) = v := DFunLike.congr_fun (hb i).2 v
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ht : S (S v) = v + v := by
    rw [hs, map_smul, show S (A false v) = A false (S v) from DFunLike.congr_fun hc'.eq v,
      hs, map_smul, hap, smul_smul, ← sq, hr, two_smul]
  simp only [S, add_apply, map_add, hbp] at ht
  calc
    _ = (v + B true (B false v) + (B false (B true v) + v)) - (v + v) := by abel
    _ = 0 := sub_eq_zero.mpr ht

include hv ha hb in
theorem equality_anticommutes_left (hc : ∀ i j, Commute (A i) (B j))
    (h : chsh (table v A B) = 2 * Real.sqrt 2) :
    A false (A true v) + A true (A false v) = 0 := by
  have hswap (i j : Bool) : table v B A i j = table v A B j i := by
    exact congrArg (fun y => (⟪v, y⟫_ℂ).re) (DFunLike.congr_fun (hc j i).eq.symm v)
  apply equality_anticommutes_right v hv B A hb ha (fun i j => (hc j i).symm)
  rw [← h, chsh, chsh]
  simp only [hswap]
  ring

theorem experiment_boundary :
    alternate experiment = 0 ∧ chsh experiment ^ 2 + alternate experiment ^ 2 = 8 := by
  have hz : alternate experiment = 0 := by
    simp [alternate, experiment, correlation_eq, alice, bob]
  rw [hz, chsh_exact]
  norm_num [mul_pow, Real.sq_sqrt]

end QM.Bell
