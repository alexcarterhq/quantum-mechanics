module

public import QM.Ensemble.Equilibrium
public import QM.Ensemble.PureDistance
public import QM.Planck.Limits
import Mathlib.Tactic.Ring

/-!
# Planck populations as measurements of the quantum harmonic oscillator
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
open scoped ENNReal
variable (Q : Wave.Oscillator) {β : ℝ}

theorem canonical_condition (β : ℝ) :
    Summable (boltzmann Q.system β) ↔ 0 < β := Planck.summable_iff Q β

/-- Totalized trace-class sum for limits. Only positive inverse temperatures
give canonical states, as expressed by `canonical_condition`. -/
def oscillator (β : ℝ) : TraceClass Wave.Hilbert := mixture Q.system.modes (Planck.weight Q β)

def canonical (hβ : 0 < β) : DensityOperator Wave.Hilbert :=
  gibbs Q.system ((canonical_condition Q β).mpr hβ)

theorem canonical_val (hβ : 0 < β) : (canonical Q hβ).val = oscillator Q β := rfl

theorem oscillator_law (hβ : 0 < β) :
    (law Q.system.resolution (canonical Q hβ) : Measure ℝ) =
      Measure.sum (fun n => ENNReal.ofReal (Planck.weight Q β n) • Measure.dirac (Q.energy n)) :=
  gibbs_law Q.system ((canonical_condition Q β).mpr hβ)

theorem oscillator_level (hβ : 0 < β) (n : ℕ) :
    (law Q.system.resolution (canonical Q hβ) : Measure ℝ).real {Q.energy n} =
      (1 - Planck.ratio Q β) * Planck.ratio Q β ^ n := by
  rw [← Planck.weight_eq Q hβ n]
  exact gibbs_atom Q.system ((canonical_condition Q β).mpr hβ) n
    (fun _ e => Q.energy_strictMono.injective e)

theorem oscillator_mean (hβ : 0 < β) :
    (∫ E, E ∂(law Q.system.resolution (canonical Q hβ) : Measure ℝ)) =
      Planck.spacing Q * (1 / 2 + 1 / (Real.exp (β * Planck.spacing Q) - 1)) := by
  rw [← Planck.meanEnergy_eq Q hβ]
  exact gibbs_integral Q.system ((canonical_condition Q β).mpr hβ) id
    (Planck.meanEnergy_hasSum Q hβ)

theorem oscillator_variance (hβ : 0 < β) :
    (∫ E, (E - Planck.meanEnergy Q β) ^ 2 ∂(law Q.system.resolution (canonical Q hβ) :
        Measure ℝ)) = Planck.variance Q β :=
  gibbs_integral Q.system ((canonical_condition Q β).mpr hβ)
    (fun E => (E - Planck.meanEnergy Q β) ^ 2) (Planck.variance_hasSum Q hβ)

theorem oscillator_truncation (hβ : 0 < β) (N : ℕ) :
    ‖oscillator Q β - ∑ n ∈ Finset.range N, (Planck.weight Q β n : ℂ) •
      rankOne (Q.system.modes n) (Q.system.modes n)‖ = Planck.ratio Q β ^ N := by
  rw [oscillator,truncation_error _ _ Q.system.modes.orthonormal.norm_eq_one
    (fun i => (Planck.weight_pos Q hβ i).le) (Planck.weight_hasSum Q hβ),
    Planck.weight_cutoff Q hβ,sub_sub_cancel]

theorem oscillator_distance (hβ : 0 < β) :
    ‖oscillator Q β - rankOne (Q.system.modes 0) (Q.system.modes 0)‖ =
      2 * Real.exp (-β * Planck.spacing Q) := by
  rw [oscillator,distance_to_mode _ _ (Planck.weight_hasSum Q hβ)
    (fun i => (Planck.weight_pos Q hβ i).le),Planck.weight_eq Q hβ,
    pow_zero,mul_one,sub_sub_cancel]
  rfl

/-- Convergence of the full thermal state, in trace norm. -/
theorem oscillator_cold :
    Tendsto (oscillator Q) atTop (𝓝 (rankOne (Q.system.modes 0) (Q.system.modes 0))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (Planck.ratio_cold Q).const_mul 2
  rw [mul_zero] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun β hβ => (oscillator_distance Q hβ).symm)

end QM.Ensemble
