module

public import QM.WaveOperators.RadialRescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the two radial factors

The off-resonant factor has size at least `p+ρ`. Its partner has size
at least `max(1,|s|)` after rescaling. Together these absorb all powers
of the wave number in the free transform, right down to `ℓ=0`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics Constants Complex
open scoped Topology

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (d : Direction) (W : Band) (k : ℝ) (l : ℕ)
local notation "σ" => signum d
local notation "a" => kineticCoeff A

theorem far_norm (t ρ p : ℝ) :
    p + ρ ≤ ‖pole (exponent d t p) (-(σ * ρ))‖ := by
  refine le_trans (le_abs_self (p + ρ)) ?_
  have h := abs_im_le_norm (pole (exponent d t p) (-(σ * ρ)))
  have he : (pole (exponent d t p) (-(σ * ρ))).im = -(σ * (p+ρ)) := by
    simp [pole,exponent,mul_add,add_comm]
  rw [he,abs_neg,abs_mul,signum_abs,one_mul] at h
  exact h

theorem point_upper {t ρ s : ℝ} (ht : 1 ≤ t) (hp : point d t ρ s ≤ W.hi) :
    ρ ≤ (W.hi + 1) * ‖pole 1 s‖ := by
  have hs : σ * s / t ≤ ‖pole 1 s‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_div,abs_mul,signum_abs,one_mul,abs_of_pos (zero_lt_one.trans_le ht)]
    exact (div_le_self (abs_nonneg _) ht).trans (pole_abs_le s)
  have hh := mul_le_mul_of_nonneg_left (pole_one_le s) W.nonneg
  unfold point at hp
  linarith

def massFactor (ρ : ℝ) : ℝ := κ A ^ 2 + ρ ^ 2

theorem massFactor_pos (ρ : ℝ) : 0 < massFactor A ρ :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (κ_pos A)) (sq_nonneg _)

def geometricBound : ℝ :=
  (κ A ^ 2 / W.lo ^ 2 + 1) * (κ A ^ 2 / W.lo + (W.hi + 1)) ^ l

theorem geometricBound_pos : 0 < geometricBound A W l := by
  have hw := W.pos
  have he := W.nonneg
  unfold geometricBound
  positivity

private theorem combine_factors {ρ r u : ℝ}
    (hρ : 0 < ρ) (hr : W.lo ≤ r) (h₁ : ρ ≤ r) (h₂ : ρ ≤ (W.hi+1) * u) (hu : 1 ≤ u) :
    massFactor A ρ ^ (l+1) * u^2 ≤ geometricBound A W l * r^(l+2) * u^(l+2) := by
  have hr' := W.pos.trans_le hr
  have hu' := zero_lt_one.trans_le hu
  have h₃ : massFactor A ρ ≤ (κ A ^ 2 / W.lo ^ 2 + 1) * r^2 := by
    rw [add_mul,one_mul,massFactor]
    apply add_le_add _ (pow_le_pow_left₀ hρ.le h₁ 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos W.pos)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ W.pos.le hr 2) (sq_nonneg _)
  have h₄ : massFactor A ρ ≤ (κ A ^ 2 / W.lo + (W.hi + 1)) * r * u := by
    rw [add_mul,add_mul,massFactor]
    apply add_le_add
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ W.pos,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hr.trans (le_mul_of_one_le_right hr'.le hu)) (sq_nonneg _)
    · rw [sq, mul_comm (W.hi+1) r, mul_assoc]
      exact mul_le_mul h₁ h₂ hρ.le hr'.le
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (massFactor_pos A ρ).le h₄ l) h₃ (massFactor_pos A ρ).le
      (pow_nonneg ((massFactor_pos A ρ).le.trans h₄) l)) (sq_nonneg u)).trans ?_
  unfold geometricBound
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem geometric_estimate {t ρ s : ℝ} (ht : 1 ≤ t) (hρ : 0 < ρ)
    (hp : W.val (point d t ρ s) ≠ 0) :
    massFactor A ρ ^ (l+1) * (1+s^2) ≤
      geometricBound A W l * ‖pole (exponent d t (point d t ρ s)) (-(σ * ρ))‖^(l+2) *
        ‖pole 1 s‖^(l+2) := by
  obtain ⟨h₁,h₂⟩ := W.support hp
  have hr := far_norm d t ρ (point d t ρ s)
  rw [← pole_one_sq]
  exact combine_factors A W l hρ
    (h₁.trans ((le_add_of_nonneg_right hρ.le).trans hr))
    ((le_add_of_nonneg_left (W.pos.le.trans h₁)).trans hr)
    (point_upper d W ht h₂) (pole_one_le s)

def numeratorBound : ℝ := 2 * (1 + W.hi) * ((l : ℝ)+1) + |k / a|

theorem numeratorBound_nonneg : 0 ≤ numeratorBound A W k l := by
  have h := W.nonneg
  unfold numeratorBound
  positivity

theorem numerator_bound {t p : ℝ} (ht : 1 ≤ t) (hp : W.val p ≠ 0) :
    ‖numerator A k l (exponent d t p)‖ ≤ numeratorBound A W k l := by
  have hx : ‖exponent d t p‖ ≤ 1 + W.hi := by
    unfold exponent
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le ht)),
      norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_mul,signum_abs,one_mul,
      abs_of_pos (W.pos.trans_le (W.support hp).1)]
    exact add_le_add (inv_le_one_of_one_le₀ ht) (W.support hp).2
  unfold numerator
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_ofNat,← ofReal_div,norm_real,Real.norm_eq_abs,
    ← ofReal_one,← ofReal_natCast,← ofReal_add,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (l : ℝ) + 1 by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num))
    (by positivity)) le_rfl

end QM.WaveOperators.Dollard.Laplace
