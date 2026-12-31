module

public import QM.Adiabatic.Frame
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Geometry of the magnetic field

The chosen orientation rotates positive z toward negative y. The field
has constant length, and the Hamiltonian and projectors are smooth.
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin

theorem direction_components (Ω t : ℝ) :
    direction Ω t =
      (Real.cos (Ω * t) : ℂ) • pauliZ - (Real.sin (Ω * t) : ℂ) • pauliY := by
  have hs := Real.sin_two_mul (Ω * t / 2)
  have hc := Real.cos_two_mul' (Ω * t / 2)
  rw [show 2 * (Ω * t / 2) = Ω * t by ring] at hs hc
  rw [direction, frame, star_rotation isSelfAdjoint_pauliX, hs, hc]
  apply ContinuousLinearMap.ext
  intro v
  change rotation pauliX (Ω * t) (pauliZ (rotation pauliX (-(Ω * t)) v)) =
    ((Real.cos (Ω * t / 2) ^ 2 - Real.sin (Ω * t / 2) ^ 2 : ℝ) : ℂ) • pauliZ v -
      ((2 * Real.sin (Ω * t / 2) * Real.cos (Ω * t / 2) : ℝ) : ℂ) • pauliY v
  rw [rotation_apply, rotation_apply, neg_div, Real.sin_neg, Real.cos_neg]
  apply PiLp.ext
  intro i
  fin_cases i <;> apply Complex.ext <;>
    simp [pauliX, pauliY, pauliZ, mat_apply, sq, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

theorem direction_contDiff (Ω : ℝ) (n : ℕ) : ContDiff ℝ n (direction Ω) := by
  rw [funext (direction_components Ω)]
  have hp : ContDiff ℝ n (fun t : ℝ => Ω * t) := contDiff_const.mul contDiff_id
  exact ((Complex.ofRealCLM.contDiff.comp hp.cos).smul_const pauliZ).sub
    ((Complex.ofRealCLM.contDiff.comp hp.sin).smul_const pauliY)

theorem hamiltonian_contDiff (h : Hbar) (ω Ω : ℝ) (n : ℕ) :
    ContDiff ℝ n (hamiltonian h ω Ω) := by
  exact (contDiff_const (c := (energy h ω : ℂ))).smul (direction_contDiff Ω n)

theorem ground_contDiff (Ω : ℝ) (n : ℕ) : ContDiff ℝ n (ground Ω) := by
  rw [funext (ground_formula Ω)]
  exact (contDiff_const (c := (2 : ℂ)⁻¹)).smul (contDiff_const.sub (direction_contDiff Ω n))

theorem excited_contDiff (Ω : ℝ) (n : ℕ) : ContDiff ℝ n (excited Ω) :=
  contDiff_const.sub (ground_contDiff Ω n)

theorem direction_half_turn : direction Real.pi 1 = -pauliZ := by
  rw [direction_components, mul_one, Real.cos_pi, Real.sin_pi, Complex.ofReal_zero,
    Complex.ofReal_neg, Complex.ofReal_one]
  apply ContinuousLinearMap.ext
  intro v
  change (-1 : ℂ) • pauliZ v - (0 : ℂ) • pauliY v = -(pauliZ v)
  rw [zero_smul, sub_zero, neg_one_smul]

theorem excited_half_turn : excited Real.pi 1 = zMinus := by
  rw [excited, ground_formula, direction_half_turn, zMinus]
  apply ContinuousLinearMap.ext
  intro v
  change v - (2 : ℂ)⁻¹ • (v - -pauliZ v) = (2 : ℂ)⁻¹ • (v - pauliZ v)
  rw [sub_neg_eq_add, smul_add, smul_sub, ← sub_sub]
  have hc : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [sub_left_inj, sub_eq_iff_eq_add, ← add_smul, hc, one_smul]

end QM.Adiabatic
end
