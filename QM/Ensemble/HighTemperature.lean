module

public import QM.Ensemble.Oscillator
public import QM.Ensemble.OperatorNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# High temperature in operator norm and in trace norm
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable (Q : Wave.Oscillator) {β k : ℝ}

theorem oscillator_norm (hβ : 0 < β) :
    ‖toOperator (oscillator Q β)‖ = 1 - Planck.ratio Q β := by
  have hmax (n : ℕ) : Planck.weight Q β n ≤ Planck.weight Q β 0 := by
    rw [Planck.weight_eq Q hβ,Planck.weight_eq Q hβ,pow_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_one₀ (Planck.ratio_pos Q β).le (Planck.ratio_lt_one Q hβ).le)
      (sub_nonneg.mpr (Planck.ratio_lt_one Q hβ).le)
  rw [oscillator,diagonal_norm Q.system _ (Planck.weight_hasSum Q hβ).summable
    (fun n => (Planck.weight_pos Q hβ n).le) 0 hmax,Planck.weight_eq Q hβ,pow_zero,mul_one]

theorem oscillator_trace_norm (hβ : 0 < β) : ‖oscillator Q β‖ = 1 :=
  mixture_norm _ _ Q.system.modes.orthonormal.norm_eq_one
    (fun i => (Planck.weight_pos Q hβ i).le) (Planck.weight_hasSum Q hβ)

theorem oscillator_purity (hβ : 0 < β) :
    trace (toOperator (oscillator Q β) • oscillator Q β) =
      (((1 - Planck.ratio Q β) / (1 + Planck.ratio Q β) : ℝ) : ℂ) := by
  rw [← canonical_val Q hβ,canonical,gibbs_purity]
  apply congrArg Complex.ofReal
  change Planck.partition Q (β+β) / Planck.partition Q β ^ 2 = _
  have hr := Planck.ratio_lt_one Q hβ
  have h₁ := sub_pos.mpr hr
  have h₂ := add_pos zero_lt_one (Planck.ratio_pos Q β)
  have h₃ := Real.exp_pos (-β * Q.energy 0)
  have ha (z : ℝ) : Real.exp (-(β + β) * z) = (Real.exp (-β * z)) ^ 2 := by
    rw [neg_add,mul_comm,mul_add,mul_comm z,Real.exp_add,pow_two]
  have hb : Planck.ratio Q (β+β) = (Planck.ratio Q β)^2 := ha _
  rw [Planck.partition_eq Q (add_pos hβ hβ),Planck.partition_eq Q hβ,hb,ha,
    show 1 - Planck.ratio Q β ^ 2 = (1 - Planck.ratio Q β) * (1 + Planck.ratio Q β) by ring]
  field_simp

theorem oscillator_hot (hk : 0 < k) :
    Tendsto (fun T => toOperator (oscillator Q (Thermal.inverseTemperature k T)))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (Planck.ratio_hot Q hk)
  rw [sub_self] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun T hT =>
    (oscillator_norm Q (Thermal.inverseTemperature_pos hk hT)).symm)

/-- Every fixed energy band loses its probability, but total probability
remains one. A trace-norm limit at infinite temperature is impossible. -/
theorem oscillator_no_hot_limit (hk : 0 < k) (A : TraceClass Wave.Hilbert) :
    ¬ Tendsto (fun T => oscillator Q (Thermal.inverseTemperature k T)) atTop (𝓝 A) := by
  intro ht
  have hu := (toOperatorL.continuous.tendsto A).comp ht
  have he : A = 0 := toOperator_injective (by
    rw [map_zero]
    exact tendsto_nhds_unique hu (oscillator_hot Q hk))
  have ha : ‖A‖ = 1 :=
    tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr'
      ((eventually_gt_atTop 0).mono fun T hT =>
        (oscillator_trace_norm Q (Thermal.inverseTemperature_pos hk hT)).symm))
  rw [he,norm_zero] at ha
  exact zero_ne_one ha

end QM.Ensemble
