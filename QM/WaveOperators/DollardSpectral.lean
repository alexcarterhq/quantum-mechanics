module

public import QM.WaveOperators.DollardShift
public import QM.Coulomb.Ground
public import QM.WaveOperators.EnergyLaw

/-!
# Spectral consequences of the Dollard intertwining

Energy laws, domains and generators pass through the Coulomb wave
operators. Their closed ranges carry only absolutely continuous,
nonnegative energy. Every bound state is orthogonal to both ranges.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A
local notation "T" => Coulomb.hamiltonian A
local notation "hT" => Coulomb.closure_self_adjoint A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

theorem evolve (s : ℝ) (x : H) :
    Spectral.evolve T hT ℏ s (wave A d x) = wave A d (Spectral.evolve K hK ℏ s x) :=
  intertwines A d s x

theorem diagonalMeasure (x : H) :
    (Spectral.resolution T hT).diagonalMeasure (wave A d x) =
      (Spectral.resolution K hK).diagonalMeasure x := by
  apply Measure.ext_of_charFun
  funext s
  rw [Symmetry.spectral_characteristic T hT ℏ, Symmetry.spectral_characteristic K hK ℏ,
    evolve, LinearIsometry.inner_map_map]

theorem energyLaw (x : H) (hx : ‖x‖ = 1) :
    Spectral.energyLaw T hT (wave A d x) ((norm_wave A d x).trans hx) =
      Spectral.energyLaw K hK x hx :=
  Subtype.ext (diagonalMeasure A d x)

theorem domain_iff (x : H) : wave A d x ∈ (T).domain ↔ x ∈ (K).domain := by
  rw [Spectral.domain_iff_second_moment T hT, Spectral.domain_iff_second_moment K hK,
    diagonalMeasure]

theorem generator (x : (K).domain) :
    T ⟨wave A d (x : H), (domain_iff A d _).mpr x.2⟩ = wave A d (K x) :=
  (generator_of_evolve (wave A d).toContinuousLinearMap (evolve A d) x).choose_spec

theorem event_weight {E : Set ℝ} (hE : MeasurableSet E) (x : H) :
    Projective.weight (Spectral.event T hT E) (wave A d x) =
      Projective.weight (Spectral.event K hK E) x := by
  have he := congrArg (fun μ : Measure ℝ => (μ E).toReal) (diagonalMeasure A d x)
  simp only [WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hE,
    ENNReal.toReal_ofReal (sq_nonneg _)] at he
  exact he

theorem event {E : Set ℝ} (hE : MeasurableSet E) (x : H) :
    Spectral.event T hT E (wave A d x) = wave A d (Spectral.event K hK E x) := by
  let R := Spectral.event T hT E
  let Q := Spectral.event K hK E
  have hr : IsStarProjection R := Spectral.event_projection _ _ _
  have hq : IsStarProjection Q := Spectral.event_projection _ _ _
  have he (y : H) : Projective.weight R (wave A d y) = Projective.weight Q y :=
    event_weight A d hE y
  have hz : R (wave A d (x - Q x)) = 0 := by
    rw [← Projective.weight_zero_iff, he, Projective.weight_zero_iff, map_sub,
      Projective.project_twice hq, sub_self]
  have ho := Projective.weight_add_complement hr (wave A d (Q x))
  have hqq : Projective.weight Q (Q x) = ‖Q x‖ ^ 2 := by
    rw [Projective.weight, Projective.project_twice hq]
  rw [he, norm_wave, hqq, add_eq_left, Projective.weight_zero_iff,
    sub_apply, one_apply_eq_self, sub_eq_zero] at ho
  rw [map_sub, map_sub, sub_eq_zero, ← ho] at hz
  exact hz

/-- The incoming or outgoing interacting scattering subspace. -/
abbrev scatteringSpace : Submodule ℂ H := (wave A d).toLinearMap.range

theorem scatteringSpace_closed : IsClosed (scatteringSpace A d : Set H) :=
  (wave A d).isometry.isClosedEmbedding.isClosed_range

theorem scatteringSpace_evolve {x : H} (hx : x ∈ scatteringSpace A d) (s : ℝ) :
    Coulomb.propagator A s x ∈ scatteringSpace A d := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (evolve A d s y).symm⟩

theorem scatteringSpace_event {x : H} (hx : x ∈ scatteringSpace A d)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Spectral.event T hT E x ∈ scatteringSpace A d := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, (event A d hE y).symm⟩

theorem absolutelyContinuous {x : H} (hx : x ∈ scatteringSpace A d) :
    (Spectral.resolution T hT).diagonalMeasure x ≪ volume := by
  obtain ⟨y,hy⟩ := hx
  rw [← show wave A d y = x from hy, diagonalMeasure]
  exact (P).free_absolutelyContinuous y

theorem energy_nonnegative {x : H} (hx : x ∈ scatteringSpace A d) :
    (Spectral.resolution T hT).diagonalMeasure x (Iio 0) = 0 := by
  obtain ⟨y,hy⟩ := hx
  rw [← show wave A d y = x from hy, diagonalMeasure]
  exact (P).free_energy_nonnegative y

theorem singular_orthogonal (x : H) {s : Set ℝ} (hs : MeasurableSet s) (hz : volume s = 0)
    (hx : ∀ᵐ E ∂(Spectral.resolution T hT).diagonalMeasure x, E ∈ s) :
    x ∈ (scatteringSpace A d)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  let Q := Spectral.event T hT s
  have hQ : IsStarProjection Q := Spectral.event_projection _ _ _
  have he : Q x = x := (Spectral.event_fixed_iff _ _ hs x).mpr hx
  have h0 : Q y = 0 := (Spectral.diagonal_zero_iff _ _ hs y).mp
    (absolutelyContinuous A d hy hz)
  rw [← he, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hQ.isSelfAdjoint.star_eq, h0, inner_zero_left]

theorem eigen_orthogonal (x : (T).domain) (E : ℝ) (hx : T x = (E : ℂ) • (x : H)) :
    (x : H) ∈ (scatteringSpace A d)ᗮ :=
  singular_orthogonal A d x (measurableSet_singleton E) (measure_singleton E)
    ((Spectral.event_fixed_iff _ _ (measurableSet_singleton E) _).mp
      ((Spectral.fixed_singleton _ _ _ E).mpr ⟨x.2,hx⟩))

/-- For an attractive field there is a genuine bound-state obstruction
to surjectivity onto the whole Hilbert space. -/
theorem not_surjective (hk : 0 < A.k) : ¬ Function.Surjective (wave A d) := by
  intro hs
  obtain ⟨x, hx, he⟩ := Coulomb.level_eigenvector A hk 0
  have ho := eigen_orthogonal A d x _ he.1
  have hm : (x : H) ∈ scatteringSpace A d := hs _
  have hz := (Submodule.mem_orthogonal _ _).mp ho _ hm
  rw [inner_self_eq_zero] at hz
  exact one_ne_zero ((show ‖(x : H)‖ = 1 from hx).symm.trans (norm_eq_zero.mpr hz))

end QM.WaveOperators.Dollard
