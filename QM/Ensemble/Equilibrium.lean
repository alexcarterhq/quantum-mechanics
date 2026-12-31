module

public import QM.Ensemble.EnergyLaw
public import QM.Dilation.Trace

/-!
# Heat as spectral calculus and invariance under unitary transport
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : Wave.EnergyBasis ι H)

/-- A globally bounded representative of the Boltzmann factor. The
clipping occurs only away from the occupied energies. -/
def heatSymbol (β : ℝ) (E : ℝ) : ℂ :=
  (min (Real.exp (-β * E)) (partition B β) : ℝ)

variable {β : ℝ} (hZ : Summable (boltzmann B β))

omit [CompleteSpace H] in
theorem symbol_measurable : Measurable (heatSymbol B β) := by
  unfold heatSymbol
  fun_prop

omit [CompleteSpace H] in
theorem symbol_bounded : ∃ C : ℝ, ∀ E, ‖heatSymbol B β E‖ ≤ C := by
  have hn : 0 ≤ partition B β := tsum_nonneg fun i => (boltzmann_pos B β i).le
  refine ⟨partition B β,fun E => ?_⟩
  rw [heatSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (le_min (Real.exp_pos _).le hn)]
  exact min_le_right _ _

include hZ in
theorem heat_function :
    toOperator (heat B β) =
      Symmetry.boundedFunction B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op
        (symbol_measurable B) (symbol_bounded B) (f := heatSymbol B β) := by
  apply ext_modes B.modes
  intro i
  rw [heat_mode B hZ,B.boundedFunction_mode,heatSymbol,
    min_eq_left (show Real.exp (-β * B.level i) ≤ partition B β from boltzmann_le B hZ i)]
  rfl

theorem push_fixed (ρ : DensityOperator H) (U : H →L[ℂ] H)
    (hu : U ∈ unitary (H →L[ℂ] H)) (hc : Commute U (toOperator ρ.val)) :
    Dilation.push U ρ.val = ρ.val := by
  apply toOperator_injective
  change U * (toOperator ρ.val * star U) = _
  rw [← mul_assoc,hc.eq,mul_assoc,hu.2,mul_one]

theorem fixed [Nonempty ι] (h : Hbar) (t : ℝ) :
    Dilation.push (Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t)
      (gibbs B hZ).val = (gibbs B hZ).val :=
  push_fixed _ _ (Spectral.unitary _ _ h t) (gibbs_stationary B hZ h t)

end QM.Ensemble
