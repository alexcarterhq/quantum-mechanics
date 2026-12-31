module

public import QM.Projection
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
public import Physlib.ProbabilisticTheory.Measurement.Distribution
public import Physlib.ProbabilisticTheory.Measurement.POVM
public import Physlib.ProbabilisticTheory.State.Pairing
public import Physlib.ProbabilisticTheory.Channel.Convex
public import Physlib.ProbabilisticTheory.CStarAlgebra.Effect
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.RankOne

/-!
# States, effects and Born probabilities

The operational postulate pairs a state with an effect. On the bounded
observables of a Hilbert space this gives the density-operator trace formula.
We prove that a unit vector gives the same state through its rank-one
density operator and through its ray. Normality then supplies actual
countably additive probability measures for arbitrary measurable outcomes.
-/

@[expose] public section
noncomputable section

namespace QM.Measurement
open ProbabilisticTheory QuantumMechanics ContinuousLinearMap MeasureTheory
open scoped ComplexOrder InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- State–effect pairing. The admissible effects are the operators between zero and one. -/
def born (ω : (quantum H).State) (e : (quantum H).Effect) : ℝ := ω e

theorem born_mem (ω : (quantum H).State) (e : (quantum H).Effect) :
    born ω e ∈ Set.Icc (0 : ℝ) 1 := ω.apply_mem_Icc e

theorem states_ext {ω σ : (quantum H).State}
    (h : ∀ e, born ω e = born σ e) : ω = σ :=
  State.ext_of_effect_eq h

/-- Classical randomization of preparations is affine at every detector. -/
theorem born_mix (ω σ : (quantum H).State) (p : unitInterval) (e : (quantum H).Effect) :
    born (Channel.mix ω σ p) e = (p : ℝ) * born ω e + (1 - (p : ℝ)) * born σ e := by
  change Channel.mix ω σ p e = _
  rw [Channel.mix_apply]
  rfl

/-- Sharp effects are precisely orthogonal projections. -/
theorem sharp_iff (e : (quantum H).Effect) :
    Effect.IsSharp e ↔ IsStarProjection (e : H →L[ℂ] H) :=
  Effect.isSharp_iff_isStarProjection e

theorem born_density (ρ : DensityOperator H) (e : (quantum H).Effect) :
    born ρ.toState e = (ρ.val.mulRight (e : H →L[ℂ] H)).trace.re :=
  ρ.toState_apply e

/-- No overall scale or phase of the ket is part of the ray. -/
def ray (x : H) (hx : x ≠ 0) : (quantum H).State :=
  vectorState (Projectivization.mk ℂ x hx)

theorem ray_eq_iff {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    ray x hx = ray y hy ↔ Projectivization.mk ℂ x hx = Projectivization.mk ℂ y hy :=
  vectorState_inj

theorem born_ray (x : H) (hx : x ≠ 0) (e : (quantum H).Effect) :
    born (ray x hx) e = (⟪x, (e : H →L[ℂ] H) x⟫_ℂ / (‖x‖ : ℂ) ^ 2).re := by
  have h := extend_vectorState_mk x hx (e : H →L[ℂ] H)
  rw [← h]
  exact (congrArg Complex.re (State.extend_apply (ray x hx) e)).symm

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem unit_ne_zero {x : H} (hx : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)

/-- The density operator of a normalized ket, in arbitrary Hilbert dimension. -/
def ketDensity (x : H) (hx : ‖x‖ = 1) : DensityOperator H :=
  ⟨TraceClass.rankOne x x, by
    rw [TraceClass.toOperator_rankOne]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self x), by
    simpa [inner_self_eq_norm_sq_to_K, hx] using
      TraceClass.trace_smul_rankOne (1 : H →L[ℂ] H) x x⟩

theorem born_ketDensity (x : H) (hx : ‖x‖ = 1) (e : (quantum H).Effect) :
    born (ketDensity x hx).toState e = (⟪x, (e : H →L[ℂ] H) x⟫_ℂ).re := by
  rw [born_density, TraceClass.trace_mulRight]
  exact congrArg Complex.re (TraceClass.trace_smul_rankOne (e : H →L[ℂ] H) x x)

theorem ketDensity_toState (x : H) (hx : ‖x‖ = 1) :
    (ketDensity x hx).toState = ray x (unit_ne_zero hx) := by
  apply states_ext
  intro e
  rw [born_ketDensity, born_ray, hx]
  simp

theorem ray_normal (x : H) (hx : ‖x‖ = 1) : (ray x (unit_ne_zero hx)).IsNormal := by
  rw [← ketDensity_toState x hx]
  exact (ketDensity x hx).isNormal_toState

theorem born_projection {P : H →L[ℂ] H} (hp : IsStarProjection P)
    (x : H) (hx : ‖x‖ = 1) :
    born (ray x (unit_ne_zero hx)) (Effect.ofProjection hp) = Projective.weight P x := by
  rw [← ketDensity_toState x hx, born_ketDensity, Effect.coe_ofProjection,
    Projective.expectation hp, Complex.ofReal_re]

theorem density_projection {P : H →L[ℂ] H} (hp : IsStarProjection P)
    (x : H) (hx : ‖x‖ = 1) :
    ((ketDensity x hx).val.mulRight P).trace.re = ‖P x‖ ^ 2 := by
  calc
    _ = born (ketDensity x hx).toState (Effect.ofProjection hp) :=
      (born_density _ _).symm
    _ = _ := by rw [ketDensity_toState x hx]; exact born_projection hp x hx

variable {X : Type*} [MeasurableSpace X] (M : (quantum H).Measurement X)

/-- A measurement gives a POVM, with all its probabilities fixed by its effects. -/
theorem measurement_ext {N : (quantum H).Measurement X} (h : M.povm = N.povm) : M = N :=
  ProbabilisticTheory.Measurement.povm_injective h

/-- The density matrix gives the complete probability law on the outcome space. -/
def law (ρ : DensityOperator H) : ProbabilityMeasure X :=
  M.distribution ρ.toState ρ.isNormal_toState

theorem law_event (ρ : DensityOperator H) (s : ProbabilisticTheory.Classical.Event X) :
    (law M ρ : Measure X).real s =
      (ρ.val.mulRight (M.effect s : H →L[ℂ] H)).trace.re :=
  (M.measureReal_distribution ρ.toState ρ.isNormal_toState s).trans (born_density _ _)

theorem law_ket (x : H) (hx : ‖x‖ = 1) (s : ProbabilisticTheory.Classical.Event X) :
    (law M (ketDensity x hx) : Measure X).real s =
      (⟪x, (M.effect s : H →L[ℂ] H) x⟫_ℂ).re :=
  (M.measureReal_distribution _ _ s).trans (born_ketDensity x hx _)

theorem law_projective (hM : M.IsProjective) (x : H) (hx : ‖x‖ = 1)
    (s : ProbabilisticTheory.Classical.Event X) :
    (law M (ketDensity x hx) : Measure X).real s = ‖(M.effect s : H →L[ℂ] H) x‖ ^ 2 := by
  rw [law_ket, Projective.expectation ((sharp_iff _).mp (hM s)), Complex.ofReal_re]
  rfl

end QM.Measurement
