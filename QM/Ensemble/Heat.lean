module

public import QM.Ensemble.Diagonal
import Mathlib.Tactic.Ring

/-!
# Trace-class heat operators and the partition function
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : Wave.EnergyBasis ι H)

def boltzmann (β : ℝ) (i : ι) : ℝ := Real.exp (-β * B.level i)

def partition (β : ℝ) : ℝ := ∑' i, boltzmann B β i

/-- The unnormalized heat operator. Its spectral sum is used only with
the summability hypothesis, which permits finite systems at β = 0 too. -/
def heat (β : ℝ) : TraceClass H := mixture B.modes (boltzmann B β)

omit [CompleteSpace H] in
theorem boltzmann_pos (β : ℝ) (i : ι) : 0 < boltzmann B β i := Real.exp_pos _

omit [CompleteSpace H] in
theorem boltzmann_add (β γ : ℝ) (i : ι) :
    boltzmann B (β+γ) i = boltzmann B β i * boltzmann B γ i := by
  unfold boltzmann
  rw [← Real.exp_add]
  congr 1
  ring

variable {β γ : ℝ} (hZ : Summable (boltzmann B β))
include hZ

omit [CompleteSpace H] in
theorem boltzmann_le (i : ι) : boltzmann B β i ≤ partition B β :=
  hZ.le_tsum i (fun j _ => (boltzmann_pos B β j).le)

omit [CompleteSpace H] in
theorem partition_pos [Nonempty ι] : 0 < partition B β := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (boltzmann_pos B β i).trans_le (boltzmann_le B hZ i)

theorem heat_trace : trace (heat B β) = (partition B β : ℂ) :=
  mixture_trace _ _ B.modes.orthonormal.norm_eq_one hZ.hasSum

theorem heat_norm : ‖heat B β‖ = partition B β :=
  mixture_norm _ _ B.modes.orthonormal.norm_eq_one (fun j => (boltzmann_pos B β j).le) hZ.hasSum

theorem heat_mode (i : ι) :
    toOperator (heat B β) (B.modes i) = (boltzmann B β i : ℂ) • B.modes i :=
  operator_mode _ _ B.modes.orthonormal hZ i

theorem heat_nonneg : 0 ≤ toOperator (heat B β) :=
  mixture_nonneg _ _ B.modes.orthonormal.norm_eq_one hZ (fun j => (boltzmann_pos B β j).le)

omit [CompleteSpace H] in
theorem summable_add (hW : Summable (boltzmann B γ)) :
    Summable (boltzmann B (β+γ)) := by
  apply Summable.of_nonneg_of_le (fun j => (boltzmann_pos B _ j).le) _ (hW.mul_left (partition B β))
  intro i
  rw [boltzmann_add]
  exact mul_le_mul_of_nonneg_right (boltzmann_le B hZ i) (boltzmann_pos B γ i).le

theorem heat_mul (hW : Summable (boltzmann B γ)) :
    toOperator (heat B β) * toOperator (heat B γ) = toOperator (heat B (β+γ)) := by
  apply ext_modes B.modes
  intro i
  change toOperator (heat B β) (toOperator (heat B γ) (B.modes i)) = _
  rw [heat_mode B hW, map_smul,heat_mode B hZ,heat_mode B (summable_add B hZ hW),
    boltzmann_add, Complex.ofReal_mul,smul_smul,mul_comm]

end QM.Ensemble
