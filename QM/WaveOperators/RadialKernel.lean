module

public import QM.WaveOperators.RadialLaunch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rescaling the two singular factors

For time direction `σ`, the substitution `p=ρ−σs/t` makes the pole
`z+iσρ` exactly `(1+is)/t`. Its complex power contributes a phase
`exp(iση log t)`, canceling the logarithmic reference correction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics Constants Complex
open scoped Topology

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (d : Direction) (k : ℝ) (l : ℕ)
local notation "σ" => signum d
local notation "a" => kineticCoeff A

def nearIndex (ρ : ℝ) : ℂ := index l (σ * charge A k ρ)

def farIndex (ρ : ℝ) : ℂ := index l (-(σ * charge A k ρ))

def numerator (z : ℂ) : ℂ := 2 * z * ((l : ℂ) + 1) - (k : ℂ) / (a : ℂ)

theorem nearIndex_re (ρ : ℝ) : (nearIndex A d k l ρ).re = (l : ℝ) + 1 := by
  simp [nearIndex,index]

theorem farIndex_re (ρ : ℝ) : (farIndex A d k l ρ).re = (l : ℝ) + 1 := by
  simp [farIndex,index]

theorem nearIndex_pos (ρ : ℝ) : 1 ≤ (nearIndex A d k l ρ).re := by
  rw [nearIndex_re]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem farIndex_pos (ρ : ℝ) : 1 ≤ (farIndex A d k l ρ).re := by
  rw [farIndex_re]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem factor_signed (z : ℂ) (ρ : ℝ) : factor A k l z ρ =
    pole z (σ * ρ) ^ nearIndex A d k l ρ * pole z (-(σ * ρ)) ^ farIndex A d k l ρ := by
  cases d <;> simp [factor,signum,Direction.time,nearIndex,farIndex,mul_comm]

theorem signed_pole_mul (z : ℂ) (ρ : ℝ) :
    pole z (σ * ρ) * pole z (-(σ * ρ)) = (ρ : ℂ)^2 + z^2 := by
  rw [mul_comm,pole_mul,ofReal_mul,mul_pow,← ofReal_pow,signum_sq,ofReal_one,one_mul]

theorem ratio_signed {z : ℂ} (hz : z ∈ right) {ρ : ℝ} (hρ : 0 < ρ) :
    ratio A k l z ρ =
      numerator A k l z * pole z (σ * ρ) ^ (-(nearIndex A d k l ρ + 1)) *
        pole z (-(σ * ρ)) ^ (-(farIndex A d k l ρ + 1)) := by
  have h₁ := pole_ne hz (σ * ρ)
  have h₂ := pole_ne hz (-(σ * ρ))
  have hn : pole z (σ * ρ) * pole z (-(σ * ρ)) * logDerivative A k l z ρ =
      numerator A k l z := by
    have ha := Complex.ofReal_ne_zero.mpr (kineticCoeff_pos A).ne'
    rw [signed_pole_mul,numerator]
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, logDerivative_cancel A k l hz hρ,mul_sub,mul_div_cancel₀ _ ha]
    ring
  rw [ratio,factor_signed A d,← hn,cpow_neg,cpow_neg,cpow_add _ _ h₁,cpow_add _ _ h₂,
    cpow_one,cpow_one]
  have h₃ := cpow_ne_zero_iff.mpr (Or.inl h₁ : _ ∨ nearIndex A d k l ρ = 0)
  have h₄ := cpow_ne_zero_iff.mpr (Or.inl h₂ : _ ∨ farIndex A d k l ρ = 0)
  field_simp

def point (t ρ s : ℝ) : ℝ := ρ - σ * s / t

theorem pole_point (t ρ s : ℝ) :
    pole (exponent d t (point d t ρ s)) (σ * ρ) = (↑(t⁻¹ : ℝ) : ℂ) * pole 1 s := by
  unfold pole exponent point
  cases d <;> simp only [signum,Direction.time] <;> push_cast <;> ring

def edge (ρ : ℝ) : ℂ := -2 * I * (↑(σ * ρ) : ℂ)

theorem pole_far (t ρ s : ℝ) :
    pole (exponent d t (point d t ρ s)) (-(σ * ρ)) =
      (↑(t⁻¹ : ℝ) : ℂ) * pole 1 s + edge d ρ := by
  rw [← pole_point]
  unfold pole edge
  push_cast
  ring

theorem edge_slit {ρ : ℝ} (hρ : 0 < ρ) : edge d ρ ∈ slitPlane := by
  right
  cases d <;> simp [edge,signum,Direction.time,hρ.ne']

theorem edge_numerator {ρ : ℝ} (hρ : 0 < ρ) :
    numerator A k l (-I * (↑(σ * ρ) : ℂ)) =
      edge d ρ * nearIndex A d k l ρ := by
  have ha := Complex.ofReal_ne_zero.mpr (kineticCoeff_pos A).ne'
  have hr := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold numerator edge nearIndex index charge
  cases d <;> simp only [signum,Direction.time] <;> push_cast <;> field_simp <;>
    ring_nf <;> rw [I_sq] <;> ring

theorem scale_power {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    (↑(t⁻¹ : ℝ) : ℂ) ^ (-(nearIndex A d k l ρ + 1)) =
      (t : ℂ) ^ (l+2) * oscillate (σ * charge A k ρ * Real.log t) := by
  have hn : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have har : (t : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg ht.le]
    exact Real.pi_pos.ne
  rw [ofReal_inv,inv_cpow _ _ har,cpow_neg,inv_inv]
  have he : nearIndex A d k l ρ + 1 =
      (↑(l + 2 : ℕ) : ℂ) + I * (↑(σ * charge A k ρ) : ℂ) := by
    unfold nearIndex index
    push_cast
    ring
  rw [he,cpow_add _ _ hn,cpow_natCast,cpow_def_of_ne_zero hn,← ofReal_log ht.le,oscillate]
  congr 2
  push_cast
  ring

theorem scale_near {t : ℝ} (ht : 0 < t) (ρ s : ℝ) :
    pole (exponent d t (point d t ρ s)) (σ * ρ) ^ (-(nearIndex A d k l ρ + 1)) =
      (t : ℂ) ^ (l+2) * oscillate (σ * charge A k ρ * Real.log t) *
        pole 1 s ^ (-(nearIndex A d k l ρ + 1)) := by
  rw [pole_point,ofReal_mul_cpow (inv_nonneg.mpr ht.le),scale_power A d k l ht]

end QM.WaveOperators.Dollard.Laplace
