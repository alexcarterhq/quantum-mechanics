module

public import QM.WaveOperators.RadialLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The ratio of incoming and outgoing Coulomb residues

Conjugate boundary values of the principal logarithm remove the
opposite imaginary parts. The real logarithm that remains is
`log(2ρv)=log(4E/ℏ)`. This fixes the absolute phase of the scattering
operator in the reference convention `log(t)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics Constants Complex
open scoped Topology ComplexConjugate

namespace QM.WaveOperators.Dollard.Laplace

variable (A : HydrogenAtom 3) (d : Direction) (l : ℕ)
local notation "σ" => signum d

def branch (ρ : ℝ) : ℂ :=
  exp ((log (edge d ρ) + log (radialSpeed A ρ : ℂ)) *
    (I * (↑(σ * sommerfeld A ρ) : ℂ)))

def jump (ρ : ℝ) : ℂ :=
  branch A d ρ * Gamma ((l : ℂ)+1) / Gamma (nearIndex A d A.k l ρ)

theorem jump_ne (ρ : ℝ) : jump A d l ρ ≠ 0 := by
  have h : 0 < ((l : ℂ)+1).re := by simp; positivity
  exact div_ne_zero (mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos h))
    (Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le (nearIndex_pos A d A.k l ρ)))

theorem near_free (ρ : ℝ) : nearIndex A d 0 l ρ = (l : ℂ) + 1 := by
  simp [nearIndex,index,charge]

theorem far_free (ρ : ℝ) : farIndex A d 0 l ρ = (l : ℂ) + 1 := by
  simp [farIndex,index,charge]

theorem near_atom (ρ : ℝ) :
    nearIndex A d A.k l ρ = (l : ℂ) + 1 + I * (↑(σ * sommerfeld A ρ) : ℂ) := rfl

theorem far_atom (ρ : ℝ) :
    -farIndex A d A.k l ρ = -((l : ℂ)+1) + I * (↑(σ * sommerfeld A ρ) : ℂ) := by
  change -((l : ℂ) + 1 + I * (↑(-(σ * sommerfeld A ρ)) : ℂ)) = _
  rw [ofReal_neg]
  ring

theorem residue_jump {ρ : ℝ} (hρ : 0 < ρ) :
    residue A d A.k l ρ = residue A d 0 l ρ * jump A d l ρ := by
  have he := slitPlane_ne_zero (edge_slit d hρ)
  have hv := ofReal_ne_zero.mpr (radialSpeed_pos A hρ).ne'
  have hn : Gamma ((l : ℂ)+1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hb : branch A d ρ = edge d ρ ^ (I * (↑(σ * sommerfeld A ρ) : ℂ)) *
      (radialSpeed A ρ : ℂ) ^ (I * (↑(σ * sommerfeld A ρ) : ℂ)) := by
    rw [branch,add_mul,exp_add,cpow_def_of_ne_zero he,cpow_def_of_ne_zero hv]
  rw [residue,residue,jump,hb,near_free,far_free,far_atom,near_atom,
    cpow_add _ _ he,cpow_add _ _ hv]
  field_simp

theorem edge_log_sum {ρ : ℝ} (hρ : 0 < ρ) :
    log (edge .outgoing ρ) + log (edge .incoming ρ) =
      (↑(2 * Real.log (2*ρ)) : ℂ) := by
  have he : edge .incoming ρ = conj (edge .outgoing ρ) := by
    simp [edge,signum,Direction.time,map_ofNat]
  have hm : ‖edge .outgoing ρ‖ = 2*ρ := by
    simp [edge,signum,Direction.time,abs_of_pos hρ]
  have ha : arg (edge .outgoing ρ) < Real.pi := arg_lt_pi_iff.mpr (.inl (by simp [edge]))
  rw [he,log_conj _ ha.ne,add_conj,log_re,hm]

theorem branch_relation {ρ : ℝ} (hρ : 0 < ρ) :
    branch A .incoming ρ =
      oscillate (-2 * sommerfeld A ρ * Real.log (2*ρ * radialSpeed A ρ)) *
        branch A .outgoing ρ := by
  have hv := radialSpeed_pos A hρ
  have he := edge_log_sum hρ
  rw [branch,branch,oscillate,← exp_add,Real.log_mul (mul_pos zero_lt_two hρ).ne' hv.ne',
    ← ofReal_log hv.le]
  have hl : log (edge .incoming ρ) =
      (↑(2 * Real.log (2*ρ)) : ℂ) - log (edge .outgoing ρ) := by
    rw [← he,add_sub_cancel_left]
  congr 1
  rw [hl]
  simp only [signum,Direction.time]
  push_cast
  ring

theorem jump_relation {ξ : Space 3} (hξ : ξ ≠ 0) :
    jump A .incoming l (waveNumber ξ) =
      partialPhase A l ((particle A).energy ξ) * jump A .outgoing l (waveNumber ξ) := by
  let ρ := waveNumber ξ
  have hρ := waveNumber_pos hξ
  have hp : Gamma ((l : ℂ)+1+I*(sommerfeld A ρ : ℂ)) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (Rutherford.upper_re _ _)
  have hv := logarithm_scale A ξ
  rw [velocity_waveNumber] at hv
  simp only [jump,partialPhase,numberOfEnergy_eq,Rutherford.partialS]
  rw [branch_relation A hρ,hv,near_atom,near_atom]
  unfold oscillate
  simp only [signum,Direction.time,neg_one_mul,one_mul,ofReal_neg,mul_neg,← sub_eq_add_neg]
  field_simp
  rw [mul_div_mul_right _ _ hp]

end QM.WaveOperators.Dollard.Laplace
