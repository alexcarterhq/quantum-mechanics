module

public import QM.Spectral.Decay

/-!
# Frequency selection by a long time window
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory Filter PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped InnerProductSpace Topology ComplexConjugate

open Set
/-- The uniform sampling law on a unit window. The physical time is T u. -/
def window : Measure ℝ := volume.restrict (Ioc 0 1)

instance window_probability : IsProbabilityMeasure window where
  measure_univ := by simp [window]

theorem window_ac : window ≪ (volume : Measure ℝ) :=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- Sampling at T u handles either sign of the observation time. -/
def timeMean (f : ℝ → ℝ) (T : ℝ) : ℝ := ∫ u, f (T*u) ∂window

variable (h : Hbar)

theorem phase_sub_energy (E F t : ℝ) :
    phase h (E - F) t = phase h E t * conj (phase h F t) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul,map_div₀,map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

theorem phase_interchange (E u T : ℝ) :
    phase h E (T*u) = phase h u (T*E) := by
  unfold phase
  congr 1
  push_cast
  ring

/-- The characteristic function averaged over the duration T. -/
def phaseMean (T E : ℝ) : ℂ := ∫ u, phase h E (T*u) ∂window

theorem phaseMean_bound (T E : ℝ) : ‖phaseMean h T E‖ ≤ 1 := by
  have hb : ∀ᵐ u ∂window, ‖phase h E (T*u)‖ ≤ 1 :=
    Eventually.of_forall fun u => (phase_norm h _ _).le
  simpa [phaseMean] using norm_integral_le_of_norm_le_const hb

theorem phaseMean_limit (E : ℝ) :
    Tendsto (fun T => phaseMean h T E) (cocompact ℝ)
      (𝓝 (if E = 0 then (1 : ℂ) else 0)) := by
  by_cases he : E = 0
  · subst E
    simp [phaseMean,phase]
  rw [ite_eq_right he]
  have ht : Tendsto (fun T : ℝ => T*E) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulRight₀ _ he).map_cocompact.le
  refine ((phase_integral_decay h window_ac).comp ht).congr' (Eventually.of_forall fun T => ?_)
  exact integral_congr_ae (Eventually.of_forall fun u => (phase_interchange h E u T).symm)

theorem phaseMean_measurable (T : ℝ) :
    StronglyMeasurable (fun z : ℝ × ℝ => phaseMean h T (z.1 - z.2)) := by
  apply StronglyMeasurable.integral_prod_right
  exact (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
    phase h (p.1.1 - p.1.2) (T * p.2)) by unfold phase; fun_prop).stronglyMeasurable

end QM.Spectral
