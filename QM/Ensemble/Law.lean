module

public import QM.Ensemble.Decomposition

/-!
# Spectral probability laws for arbitrary density operators
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass PhyslibAlpha.ProbabilisticTheory.QuantumMechanics ContinuousLinearMapWOT
open scoped ENNReal
variable {ι Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : WOTSpectralMeasure Ω H)

/-- The law of a preparation is the weighted sum of its component laws.
This real identity is proved first, before passing to extended measures. -/
theorem trace_event (x : ι → H) (p : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hp : Summable p) (s : Set Ω) :
    HasSum (fun i => p i * ‖toCLM (P s) (x i)‖ ^ 2)
      (trace (toCLM (P s) • mixture x p)).re := by
  have h := P.isStarProjection s
  have hP : IsStarProjection (toCLM (P s)) :=
    ⟨congrArg toCLM h.isIdempotentElem,congrArg toCLM h.isSelfAdjoint⟩
  simpa only [Projective.expectation hP,Projective.weight,← Complex.ofReal_mul,
    Complex.ofReal_re] using! Complex.hasSum_re (trace_pairing x p hx hp (toCLM (P s)))

theorem sum_law_apply (x : ι → H) (p : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hn : ∀ i, 0 ≤ p i) (hp : Summable p)
    {s : Set Ω} (hs : MeasurableSet s) :
    Measure.sum (fun i => ENNReal.ofReal (p i) • P.diagonalMeasure (x i)) s =
      ENNReal.ofReal (trace (toCLM (P s) • mixture x p)).re := by
  have ht := trace_event P x p hx hp s
  rw [Measure.sum_apply _ hs,← ht.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (hn i) (sq_nonneg _)) ht.summable]
  refine tsum_congr fun i => ?_
  rw [_root_.smul_apply,P.diagonalMeasure_apply_eq_norm_sq _ _ hs,
    ENNReal.ofReal_mul (hn i)]
  rfl

variable (ρ : DensityOperator H)

theorem law_exists : ∃ μ : ProbabilityMeasure Ω, ∀ s : Set Ω, MeasurableSet s →
    (μ : Measure Ω) s = ENNReal.ofReal (trace (toCLM (P s) • ρ.val)).re := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  let ν := Measure.sum (fun i => ENNReal.ofReal (mass ρ b i) • P.diagonalMeasure (direction ρ b i))
  have he (s : Set Ω) (hs : MeasurableSet s) :
      ν s = ENNReal.ofReal (trace (toCLM (P s) • ρ.val)).re := by
    have hh := sum_law_apply P _ _ (unit_direction ρ b) (mass_nonneg ρ b)
      (mass_sum ρ b).summable hs
    rw [decomposition] at hh
    exact hh
  have hm : ν Set.univ = 1 := by
    rw [he _ MeasurableSet.univ,P.univ,toCLM_one,one_smul,ρ.property.2,
      Complex.one_re,ENNReal.ofReal_one]
  exact ⟨⟨ν,⟨hm⟩⟩,he⟩

/-- Basis-independent law of a sharp observable, even when its first
moment in the state diverges. -/
def law (P : WOTSpectralMeasure Ω H) (ρ : DensityOperator H) : ProbabilityMeasure Ω := (law_exists P ρ).choose

theorem law_apply {s : Set Ω} (hs : MeasurableSet s) :
    (law P ρ : Measure Ω) s = ENNReal.ofReal (trace (toCLM (P s) • ρ.val)).re :=
  (law_exists P ρ).choose_spec s hs

theorem law_real {s : Set Ω} (hs : MeasurableSet s) :
    (law P ρ : Measure Ω).real s = (trace (toCLM (P s) • ρ.val)).re := by
  have h := P.isStarProjection s
  have hP : IsStarProjection (toCLM (P s)) :=
    ⟨congrArg toCLM h.isIdempotentElem,congrArg toCLM h.isSelfAdjoint⟩
  rw [measureReal_def,law_apply P ρ hs,ENNReal.toReal_ofReal]
  exact (Complex.nonneg_iff.mp (trace_smul_nonneg hP.nonneg ρ.property.1)).1

theorem law_state (x : ι → H) (p : ι → ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1) :
    (law P (state x p hx hn hp) : Measure Ω) =
      Measure.sum (fun i => ENNReal.ofReal (p i) • P.diagonalMeasure (x i)) := by
  ext s hs
  rw [law_apply P _ hs,sum_law_apply P x p hx hn hp.summable hs]
  rfl

end QM.Ensemble
