module

public import QM.Lindblad.Monitoring
public import QM.Lindblad.Emission
import Mathlib.Tactic.FieldSimp

/-! # Repeated measurements do not halt Markovian spontaneous emission -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

namespace Damping

variable (h : Hbar) (γ : ℝ≥0)

def excited : Ket (Fin 2) := Ket.basis 1

theorem excited_probability (ρ : MState (Fin 2)) :
    ((returnTest excited).measure ρ true : ℝ) =
      ((readout (Fin 2)).measure ρ 1 : ℝ) := rfl

theorem monitored_excited (t : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    (model h γ).survival excited t n = Real.exp (-(γ : ℝ) * t) := by
  rw [Model.survival_eq, excited_probability, survival, ← excited_probability,
    return_self, mul_one, ← Real.exp_natCast_mul, NNReal.coe_div, NNReal.coe_natCast]
  have he : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  field_simp

theorem excited_escape : (model h γ).escape (MState.pure excited).m = γ := by
  have hlim := (model h γ).monitoring_limit excited 1
  have hconst : Tendsto ((model h γ).survival excited 1) atTop
      (𝓝 (Real.exp (-(γ : ℝ) * (↑(1:ℝ≥0) : ℝ)))) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn =>
      (monitored_excited h γ 1 n hn).symm)
  have he := tendsto_nhds_unique hlim hconst
  simpa only [NNReal.coe_one, mul_one, Real.exp_eq_exp, neg_inj] using he

theorem no_freezing {t : ℝ≥0} (ht : 0 < t) (hγ : 0 < γ) (n : ℕ) (hn : 0 < n) :
    (model h γ).survival excited t n < 1 := by
  rw [monitored_excited h γ t n hn, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (show 0 < (γ : ℝ) from hγ)) ht

end Damping

end QM.Lindblad
end
