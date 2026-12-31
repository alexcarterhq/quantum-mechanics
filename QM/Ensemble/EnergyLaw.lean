module

public import QM.Ensemble.Gibbs
public import QM.Ensemble.Law

/-!
# The complete Gibbs energy law and its possibly unbounded moments
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
open scoped ENNReal
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : Wave.EnergyBasis ι H) {β : ℝ} (hZ : Summable (boltzmann B β))

include hZ in
omit [CompleteSpace H] in
theorem countable_modes : Countable ι := by
  apply Set.countable_univ_iff.mp
  exact hZ.countable_support.mono fun i _ => (boltzmann_pos B β i).ne'

variable [Nonempty ι]

/-- The Gibbs probability measure counts every mode, including all
orthogonal states at a degenerate energy. -/
theorem gibbs_law :
    (law B.resolution (gibbs B hZ) : Measure ℝ) =
      Measure.sum (fun i => ENNReal.ofReal (weight B β i) • Measure.dirac (B.level i)) := by
  rw [gibbs,law_state]
  simp_rw [B.mode_law]

theorem gibbs_integrable (f : ℝ → ℝ) :
    Integrable f (law B.resolution (gibbs B hZ) : Measure ℝ) ↔
      Summable (fun i => weight B β i * |f (B.level i)|) := by
  let := countable_modes B hZ
  rw [gibbs_law,integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos B _ hZ).le, Real.norm_eq_abs]

theorem gibbs_integral (f : ℝ → ℝ) {a : ℝ}
    (hf : HasSum (fun i => weight B β i * f (B.level i)) a) :
    (∫ E, f E ∂(law B.resolution (gibbs B hZ) : Measure ℝ)) = a := by
  let := countable_modes B hZ
  have hi := (gibbs_integrable B hZ f).mpr (by
    simpa only [abs_mul,abs_of_pos (weight_pos B _ hZ)] using hf.summable.abs)
  rw [gibbs_law] at hi ⊢
  rw [integral_sum_dirac_eq_tsum (x := B.level) (f := f)
    (fun _ => ENNReal.ofReal_ne_top) hi.summable_of_dirac,← hf.tsum_eq]
  exact tsum_congr fun i => by
    rw [ENNReal.toReal_ofReal (weight_pos B i hZ).le,smul_eq_mul]

theorem gibbs_atom (i : ι) (hs : ∀ j, B.level j = B.level i → j = i) :
    (law B.resolution (gibbs B hZ) : Measure ℝ).real {B.level i} = weight B β i := by
  classical
  rw [measureReal_def,gibbs_law,Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single i]
  · simp [ENNReal.toReal_ofReal (weight_pos B i hZ).le]
  intro j hj
  have hn : B.level j ≠ B.level i := fun e => hj (hs j e)
  simp [hn]

end QM.Ensemble
