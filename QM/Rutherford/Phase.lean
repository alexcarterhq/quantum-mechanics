module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Coulomb partial-wave phases in the stationary convention
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open Complex

/-- For the potential −k/r one uses η = −mk/(ℏ²ρ) where ρ is the
positive wave number. The stationary convention uses log(2ρr). -/
def partialS (η : ℝ) (l : ℕ) : ℂ :=
  Gamma ((l : ℂ) + 1 + I * (η : ℂ)) / Gamma ((l : ℂ) + 1 - I * (η : ℂ))

theorem upper_re (η : ℝ) (l : ℕ) :
    0 < ((l : ℂ) + 1 + I * (η : ℂ)).re := by
  simp
  positivity

theorem lower_re (η : ℝ) (l : ℕ) :
    0 < ((l : ℂ) + 1 - I * (η : ℂ)).re := by
  simp
  positivity

theorem gamma_conjugate (η : ℝ) (l : ℕ) :
    conj (Gamma ((l : ℂ) + 1 + I * (η : ℂ))) =
      Gamma ((l : ℂ) + 1 - I * (η : ℂ)) := by
  rw [← Gamma_conj]
  simp [sub_eq_add_neg]

@[simp] theorem partialS_norm (η : ℝ) (l : ℕ) : ‖partialS η l‖ = 1 := by
  rw [partialS,norm_div,← gamma_conjugate,norm_conj]
  exact div_self (norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (upper_re η l)))

theorem partialS_ne_zero (η : ℝ) (l : ℕ) : partialS η l ≠ 0 :=
  norm_ne_zero_iff.mp ((partialS_norm η l).trans_ne one_ne_zero)

@[simp] theorem partialS_zero (l : ℕ) : partialS 0 l = 1 := by
  have h := Gamma_ne_zero_of_re_pos (upper_re 0 l)
  simp only [ofReal_zero,mul_zero,add_zero] at h
  simp [partialS,h]

theorem partialS_neg (η : ℝ) (l : ℕ) : partialS (-η) l = (partialS η l)⁻¹ := by
  simp [partialS,sub_eq_add_neg]

theorem partialS_succ (η : ℝ) (l : ℕ) :
    partialS η (l+1) = (((l : ℂ) + 1 + I * (η : ℂ)) / ((l : ℂ) + 1 - I * (η : ℂ))) *
      partialS η l := by
  have hp : ((l : ℂ)+1+I*(η : ℂ)) ≠ 0 :=
    fun hz => (upper_re η l).ne' (by rw [hz,zero_re])
  have hm : ((l : ℂ)+1-I*(η : ℂ)) ≠ 0 :=
    fun hz => (lower_re η l).ne' (by rw [hz,zero_re])
  simp only [partialS,Nat.cast_add,Nat.cast_one]
  rw [show (l : ℂ)+1+1+I*(η : ℂ) = (l : ℂ)+1+I*(η : ℂ)+1 by ring,
    show (l : ℂ)+1+1-I*(η : ℂ) = (l : ℂ)+1-I*(η : ℂ)+1 by ring,
    Gamma_add_one _ hp,Gamma_add_one _ hm,mul_div_mul_comm]

end QM.Rutherford
