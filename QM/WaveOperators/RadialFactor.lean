module

public import QM.WaveOperators.RadialWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integrating factor of the radial spectral equation

Both factors `z ± iρ` lie in the right half-plane. Principal complex
powers therefore give one holomorphic integrating factor on the full
domain. The sign of the Coulomb term follows from the derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Complex
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (k : ℝ) (l : ℕ)
local notation "a" => kineticCoeff A

def charge (ρ : ℝ) : ℝ := -k / (2 * a * ρ)

theorem charge_continuousAt {ρ : ℝ} (hρ : 0 < ρ) : ContinuousAt (charge A k) ρ :=
  continuousAt_const.div (continuousAt_const.mul (continuousAt_id' _))
    (mul_pos (mul_pos zero_lt_two (kineticCoeff_pos A)) hρ).ne'

def pole (z : ℂ) (r : ℝ) : ℂ := z + I * r

def index (η : ℝ) : ℂ := (l : ℂ) + 1 + I * η

def factor (z : ℂ) (ρ : ℝ) : ℂ :=
  pole z (-ρ) ^ index l (-charge A k ρ) * pole z ρ ^ index l (charge A k ρ)

def logDerivative (z : ℂ) (ρ : ℝ) : ℂ :=
  index l (-charge A k ρ) / pole z (-ρ) + index l (charge A k ρ) / pole z ρ

theorem pole_slit {z : ℂ} (hz : z ∈ right) (ρ : ℝ) : pole z ρ ∈ slitPlane := by
  left
  simpa only [pole, add_re, I_mul_re,ofReal_im, neg_zero, add_zero] using (show 0 < z.re from hz)

theorem pole_ne {z : ℂ} (hz : z ∈ right) (ρ : ℝ) : pole z ρ ≠ 0 :=
  slitPlane_ne_zero (pole_slit hz ρ)

theorem factor_ne {z : ℂ} (hz : z ∈ right) (ρ : ℝ) : factor A k l z ρ ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (pole_ne hz _)))
    (cpow_ne_zero_iff.mpr (.inl (pole_ne hz _)))

theorem pole_mul (z : ℂ) (ρ : ℝ) :
    pole z (-ρ) * pole z ρ = (ρ : ℂ)^2 + z^2 := by
  simp only [pole,ofReal_neg,mul_neg,← sub_eq_add_neg]
  rw [mul_comm,← sq_sub_sq,mul_pow,I_sq]
  ring

theorem pole_power_deriv {z : ℂ} (hz : z ∈ right) (ρ : ℝ) (b : ℂ) :
    HasDerivAt (fun w => pole w ρ ^ b) ((b / pole z ρ) * pole z ρ ^ b) z := by
  have hp : HasDerivAt (fun w => pole w ρ) 1 z := (hasDerivAt_id' z).add_const _
  have hd := hp.cpow_const (c := b) (pole_slit hz ρ)
  rw [cpow_sub b _ (pole_ne hz ρ),cpow_one,mul_one] at hd
  convert hd using 1
  ring

theorem factor_deriv {z : ℂ} (hz : z ∈ right) (ρ : ℝ) :
    HasDerivAt (fun w => factor A k l w ρ)
      (logDerivative A k l z ρ * factor A k l z ρ) z := by
  have hd := (pole_power_deriv hz (-ρ) (index l (-charge A k ρ))).mul
    (pole_power_deriv hz ρ (index l (charge A k ρ)))
  unfold logDerivative factor
  convert hd using 1
  ring

theorem logDerivative_cancel {z : ℂ} (hz : z ∈ right) {ρ : ℝ} (hρ : 0 < ρ) :
    ((a : ℂ) * ((ρ : ℂ)^2 + z^2)) * logDerivative A k l z ρ =
      2 * (a : ℂ) * z * ((l : ℂ) + 1) - (k : ℂ) := by
  have hp := pole_ne hz ρ
  have hm := pole_ne hz (-ρ)
  have hc : 2 * (a : ℂ) * (ρ : ℂ) * (charge A k ρ : ℂ) = -(k : ℂ) := by
    have ha := Complex.ofReal_ne_zero.mpr (kineticCoeff_pos A).ne'
    have hr := Complex.ofReal_ne_zero.mpr hρ.ne'
    unfold charge
    push_cast
    field_simp
  rw [← pole_mul,logDerivative]
  calc
    _ = (a : ℂ) * (index l (-charge A k ρ) * pole z ρ +
          index l (charge A k ρ) * pole z (-ρ)) := by field_simp
    _ = _ := by
      simp only [index,pole,ofReal_neg]
      linear_combination hc - 2 * (a : ℂ) * (ρ : ℂ) * (charge A k ρ : ℂ) * I_sq

theorem factor_continuousAt {p : ℂ × ℝ} (hz : p.1 ∈ right) (hρ : 0 < p.2) :
    ContinuousAt (fun x : ℂ × ℝ => factor A k l x.1 x.2) p := by
  have hc : ContinuousAt (fun x : ℂ × ℝ => charge A k x.2) p :=
    (charge_continuousAt A k hρ).comp continuous_snd.continuousAt
  apply ContinuousAt.mul
  · exact ContinuousAt.cpow (f := fun x : ℂ × ℝ => pole x.1 (-x.2))
      (g := fun x => index l (-charge A k x.2)) (by unfold pole; fun_prop)
      (by unfold index; fun_prop) (pole_slit hz _)
  · exact ContinuousAt.cpow (f := fun x : ℂ × ℝ => pole x.1 x.2)
      (g := fun x => index l (charge A k x.2)) (by unfold pole; fun_prop)
      (by unfold index; fun_prop) (pole_slit hz _)

theorem logDerivative_continuousAt {p : ℂ × ℝ} (hz : p.1 ∈ right) (hρ : 0 < p.2) :
    ContinuousAt (fun x : ℂ × ℝ => logDerivative A k l x.1 x.2) p := by
  have hc : ContinuousAt (fun x : ℂ × ℝ => charge A k x.2) p :=
    (charge_continuousAt A k hρ).comp continuous_snd.continuousAt
  apply ContinuousAt.add
  · exact ContinuousAt.div (f := fun x : ℂ × ℝ => index l (-charge A k x.2))
      (g := fun x => pole x.1 (-x.2)) (by unfold index; fun_prop)
      (by unfold pole; fun_prop) (pole_ne hz _)
  · exact ContinuousAt.div (f := fun x : ℂ × ℝ => index l (charge A k x.2))
      (g := fun x => pole x.1 x.2) (by unfold index; fun_prop)
      (by unfold pole; fun_prop) (pole_ne hz _)

variable {S : Set ℝ} (h : S ⊆ Ioi 0)

def factorField : Field S :=
  ⟨factor A k l,fun _ hp => (factor_continuousAt A k l hp.1 (h hp.2)).continuousWithinAt⟩

def derivativeField : Field S :=
  ⟨fun z ρ => logDerivative A k l z ρ * factor A k l z ρ,fun _ hp =>
    ((logDerivative_continuousAt A k l hp.1 (h hp.2)).mul
      (factor_continuousAt A k l hp.1 (h hp.2))).continuousWithinAt⟩

end QM.WaveOperators.Dollard.Laplace
