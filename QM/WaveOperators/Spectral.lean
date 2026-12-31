module

public import QM.WaveOperators.Scattering
public import QM.Symmetry

/-!
# Wave operators and spectral measurements

The wave operator relates the full energy laws without any domain or
normalization assumptions. It intertwines all Borel event projections
and takes the reference Hamiltonian domain onto the interacting domain
inside its range. The scattering operator commutes with all free energy
events even when unitarity has not been established.
-/

@[expose] public section
noncomputable section

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped ComplexInnerProductSpace

namespace QM.WaveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →ₗ.[ℂ] H} {ha : IsSelfAdjoint A} {hb : IsSelfAdjoint B}
variable {h : Hbar} {d : Direction}

/-- A bounded intertwiner of the time evolutions maps the generator
domains in the forward direction and intertwines the generators. -/
theorem generator_of_evolve (L : H →L[ℂ] H)
    (hc : ∀ t x, Spectral.evolve A ha h t (L x) = L (Spectral.evolve B hb h t x))
    (x : B.domain) : ∃ hx : L x ∈ A.domain, A ⟨L x, hx⟩ = L (B x) := by
  have hd : HasDerivAt (fun t => Spectral.evolve A ha h t (L x))
      (L (deriv (fun t => Spectral.evolve B hb h t (x : H)) 0)) 0 := by
    simp only [hc]
    exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (Spectral.derivative B hb h x 0).differentiableAt.hasDerivAt
  have hm := (Spectral.domain_iff_differentiable A ha h (L x) 0).mpr hd.differentiableAt
  refine ⟨hm, ?_⟩
  rw [← Spectral.generator_at_zero h A ha ⟨_, hm⟩, ← Spectral.generator_at_zero h B hb x,
    hd.deriv, map_smul]

namespace WaveOperator

variable (Ω : WaveOperator (Dynamics.ofHamiltonian h A ha) (Dynamics.ofHamiltonian h B hb) d)

theorem evolve (t : ℝ) (x : H) :
    Spectral.evolve A ha h t (Ω.W x) = Ω.W (Spectral.evolve B hb h t x) :=
  Ω.intertwines t x

/-- Equality of finite spectral measures by their characteristic functions. -/
theorem diagonalMeasure (x : H) :
    (Spectral.resolution A ha).diagonalMeasure (Ω.W x) =
      (Spectral.resolution B hb).diagonalMeasure x := by
  apply Measure.ext_of_charFun
  funext t
  rw [Symmetry.spectral_characteristic A ha h, Symmetry.spectral_characteristic B hb h,
    Ω.evolve, Ω.W.inner_map_map]

theorem energyLaw (x : H) (hx : ‖x‖ = 1) :
    Spectral.energyLaw A ha (Ω.W x) ((Ω.W.norm_map x).trans hx) =
      Spectral.energyLaw B hb x hx :=
  Subtype.ext (Ω.diagonalMeasure x)

theorem domain_iff (x : H) : Ω.W x ∈ A.domain ↔ x ∈ B.domain := by
  rw [Spectral.domain_iff_second_moment A ha, Spectral.domain_iff_second_moment B hb,
    Ω.diagonalMeasure]

theorem generator (x : B.domain) :
    A ⟨Ω.W (x : H), (Ω.domain_iff _).mpr x.2⟩ = Ω.W (B x) :=
  (generator_of_evolve Ω.W.toContinuousLinearMap Ω.evolve x).choose_spec

theorem back_generator (x : A.domain) :
    ∃ hx : Ω.back x ∈ B.domain, B ⟨Ω.back x, hx⟩ = Ω.back (A x) :=
  generator_of_evolve (ha := hb) (hb := ha) (h := h) Ω.back
    (fun t y => (Ω.back_intertwines t y).symm) x

theorem event_weight {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    Projective.weight (Spectral.event A ha s) (Ω.W x) =
      Projective.weight (Spectral.event B hb s) x := by
  have he := congrArg (fun μ : Measure ℝ => (μ s).toReal) (Ω.diagonalMeasure x)
  simp only [WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
    ENNReal.toReal_ofReal (sq_nonneg _)] at he
  exact he

/-- Every measurable energy projection intertwines, including events
of zero probability. -/
theorem event {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    Spectral.event A ha s (Ω.W x) = Ω.W (Spectral.event B hb s x) := by
  let P := Spectral.event A ha s
  let Q := Spectral.event B hb s
  have hp : IsStarProjection P := Spectral.event_projection A ha s
  have hq : IsStarProjection Q := Spectral.event_projection B hb s
  have he (y : H) : Projective.weight P (Ω.W y) = Projective.weight Q y :=
    Ω.event_weight hs y
  have hz : P (Ω.W (x - Q x)) = 0 := by
    rw [← Projective.weight_zero_iff, he, Projective.weight_zero_iff, map_sub,
      Projective.project_twice hq, sub_self]
  have ho := Projective.weight_add_complement hp (Ω.W (Q x))
  have hqq : Projective.weight Q (Q x) = ‖Q x‖ ^ 2 := by
    rw [Projective.weight, Projective.project_twice hq]
  rw [he, Ω.W.norm_map, hqq, add_eq_left,
    Projective.weight_zero_iff, sub_apply, one_apply_eq_self, sub_eq_zero] at ho
  rw [map_sub, map_sub, sub_eq_zero, ← ho] at hz
  exact hz

theorem back_event {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    Ω.back (Spectral.event A ha s x) = Spectral.event B hb s (Ω.back x) := by
  have hl (P : H →L[ℂ] H) (hp : IsStarProjection P) (u v : H) : ⟪P u, v⟫ = ⟪u, P v⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hp.isSelfAdjoint.star_eq]
  apply ext_inner_right ℂ
  intro y
  rw [Ω.back_inner, hl _ (Spectral.event_projection A ha s), Ω.event hs,
    hl _ (Spectral.event_projection B hb s), Ω.back_inner]

end WaveOperator

variable (outgoing : WaveOperator (Dynamics.ofHamiltonian h A ha)
    (Dynamics.ofHamiltonian h B hb) .outgoing)
variable (incoming : WaveOperator (Dynamics.ofHamiltonian h A ha)
    (Dynamics.ofHamiltonian h B hb) .incoming)

/-- The scattering operator preserves free energy sectors. -/
theorem scattering_commutes_event {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    scattering outgoing incoming (Spectral.event B hb s x) =
      Spectral.event B hb s (scattering outgoing incoming x) := by
  rw [scattering, WaveOperator.transfer_apply, WaveOperator.transfer_apply,
    ← incoming.event hs, outgoing.back_event hs]

theorem scattering_commutes_generator (x : B.domain) :
    ∃ hx : scattering outgoing incoming x ∈ B.domain,
      B ⟨scattering outgoing incoming x, hx⟩ = scattering outgoing incoming (B x) :=
  generator_of_evolve (ha := hb) (hb := hb) (h := h) _
    (fun t y => (scattering_commutes outgoing incoming t y).symm) x

end QM.WaveOperators
