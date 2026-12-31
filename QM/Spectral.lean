module

public import QM.Dynamics
public import QM.Projection
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.CayleySpectralData.SpecTheorem
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Flow.StoneAPI
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Flow.StoneInvariance
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.BoundedIntegralCommute
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Existence.StoneReconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unbounded Hamiltonians and the physical time convention

The spectral measure is countably additive in the weak operator topology.
Each normalized vector defines a probability measure, even if it has no
finite energy moments. The strong Schrödinger equation holds precisely
on the generator domain. The convention here is exp(−itH/ħ), while the
spectral-integral group in PhyslibAlpha is exp(+isH). The reparametrization
of time is used in both directions of Stone's theorem.
-/

@[expose] public section
noncomputable section

namespace QM.Spectral
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
open MeasureTheory ContinuousLinearMapWOT
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T)

/-- The energy PVM constructed via the Cayley transform. -/
abbrev resolution : WOTSpectralMeasure ℝ H := cayleyRealSpectralMeasure T sa

/-- The reconstruction holds in matrix elements against *every* test vector. -/
theorem reconstruct (x : T.domain) (y : H) :
    ((resolution T sa).scalarMeasure (x : H) y).Integrable id ∧
    ⟪y, T x⟫_ℂ = (resolution T sa).weakIntegral id (x : H) y := by
  have h := (unboundedSpectralTheorem T sa).reconstruction_of x
  exact ⟨h.1 y, h.2 y⟩

theorem domain_iff_second_moment (x : H) :
    x ∈ T.domain ↔ Integrable (fun r : ℝ => r ^ 2) ((resolution T sa).diagonalMeasure x) :=
  (unboundedSpectralTheorem T sa).mem_domain_iff x

/-- Orthogonal projection onto an energy event. -/
def event (s : Set ℝ) : H →L[ℂ] H := toCLM (resolution T sa s)

theorem event_projection (s : Set ℝ) : IsStarProjection (event T sa s) := by
  have hp := (resolution T sa).isStarProjection s
  exact ⟨congrArg toCLM hp.isIdempotentElem, congrArg toCLM hp.isSelfAdjoint⟩

/-- The Born law is defined for every normalized vector. -/
def energyLaw (x : H) (hx : ‖x‖ = 1) : ProbabilityMeasure ℝ :=
  ⟨(resolution T sa).diagonalMeasure x, ⟨by
    rw [WOTSpectralMeasure.diagonalMeasure_univ, hx, one_pow, ENNReal.ofReal_one]⟩⟩

theorem energyLaw_event (x : H) (hx : ‖x‖ = 1) {s : Set ℝ} (hs : MeasurableSet s) :
    (energyLaw T sa x hx : Measure ℝ).real s = Projective.weight (event T sa s) x := by
  change ((resolution T sa).diagonalMeasure x s).toReal = _
  rw [WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem energyLaw_union (x : H) (hx : ‖x‖ = 1) (s : ℕ → Set ℝ)
    (hs : ∀ n, MeasurableSet (s n)) (hd : Pairwise fun i j => Disjoint (s i) (s j)) :
    (energyLaw T sa x hx : Measure ℝ) (⋃ n, s n) =
      ∑' n, (energyLaw T sa x hx : Measure ℝ) (s n) :=
  measure_iUnion hd hs

variable (h : Hbar)

/-- Spectral time corresponding to one unit of physical time. -/
def scale (h : Hbar) : ℝ := -1 / h.val

lemma rescale (t : ℝ) : scale h * (-h.val * t) = t := by
  have hh := h.2.ne'
  unfold scale
  field_simp

lemma unscale (t : ℝ) : -h.val * (scale h * t) = t := by
  rw [mul_left_comm, rescale]

/-- A bounded unitary for each time even when its generator is unbounded. -/
def evolve (t : ℝ) : H →L[ℂ] H :=
  toCLM ((unboundedSpectralTheorem T sa).expUnitaryGroup (scale h * t))

@[simp] theorem evolve_zero : evolve T sa h 0 = 1 := by
  rw [evolve, mul_zero, (unboundedSpectralTheorem T sa).expUnitaryGroup_zero, toCLM_one]

theorem evolve_add (t s : ℝ) :
    evolve T sa h (t + s) = evolve T sa h t * evolve T sa h s := by
  rw [evolve, mul_add, (unboundedSpectralTheorem T sa).expUnitaryGroup_add, toCLM_mul]
  rfl

theorem unitary (t : ℝ) : evolve T sa h t ∈ _root_.unitary (H →L[ℂ] H) := by
  have hu := (unboundedSpectralTheorem T sa).expUnitaryGroup.mem_unitary (scale h * t)
  exact ⟨congrArg toCLM hu.1, congrArg toCLM hu.2⟩

theorem norm_evolve (t : ℝ) (x : H) : ‖evolve T sa h t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (unitary T sa h t) x

theorem strong_continuity (x : H) : Continuous (fun t => evolve T sa h t x) :=
  ((unboundedSpectralTheorem T sa).expUnitaryGroup_continuous_apply x).comp
    (continuous_const.mul continuous_id)

/-- The energy spectral projections commute with the propagator. -/
theorem commute_event (t : ℝ) (s : Set ℝ) :
    Commute (evolve T sa h t) (event T sa s) :=
  WOTSpectralMeasure.boundedIntegral_commute (resolution T sa)
    (T := event T sa s) (fun r => ((resolution T sa).commute r s).eq)
    (WOTSpectralMeasure.expFunction_measurable (scale h * t))
    (WOTSpectralMeasure.expFunction_bounded (scale h * t))

/-- Conservation of the entire energy law requires no domain condition. -/
theorem law_conserved (t : ℝ) (x : H) (hx : ‖x‖ = 1) :
    energyLaw T sa (evolve T sa h t x) ((norm_evolve T sa h t x).trans hx) =
      energyLaw T sa x hx := by
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  have he : event T sa s (evolve T sa h t x) = evolve T sa h t (event T sa s x) :=
    DFunLike.congr_fun (commute_event T sa h t s).eq.symm x
  change (resolution T sa).diagonalMeasure _ s = (resolution T sa).diagonalMeasure _ s
  rw [WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs]
  change ENNReal.ofReal (‖event T sa s (evolve T sa h t x)‖ ^ 2) =
    ENNReal.ofReal (‖event T sa s x‖ ^ 2)
  rw [he, norm_evolve]

/-- A state in the domain remains in the domain for all time. -/
theorem preserves_domain (x : T.domain) (t : ℝ) : evolve T sa h t (x : H) ∈ T.domain :=
  (unboundedSpectralTheorem T sa).expUnitaryGroup_translate_mem x _

theorem intertwines (x : T.domain) (t : ℝ) :
    T ⟨evolve T sa h t (x : H), preserves_domain T sa h x t⟩ = evolve T sa h t (T x) :=
  (unboundedSpectralTheorem T sa).expUnitaryGroup_translate x _

theorem energy_conserved (x : T.domain) (t : ℝ) :
    ⟪evolve T sa h t (x : H), T ⟨_, preserves_domain T sa h x t⟩⟫_ℂ = ⟪(x : H), T x⟫_ℂ := by
  rw [intertwines]
  exact ContinuousLinearMap.inner_map_map_of_mem_unitary (unitary T sa h t) _ _

omit [CompleteSpace H] in
private lemma real_csmul (c : ℝ) (a : ℂ) (x : H) :
    c • a • x = ((c : ℂ) * a) • x := by
  rw [← Complex.coe_smul, smul_smul]

theorem derivative (x : T.domain) (t : ℝ) :
    HasDerivAt (fun r => evolve T sa h r (x : H))
      ((-Complex.I / (h.val : ℂ)) • T ⟨_, preserves_domain T sa h x t⟩) t := by
  let D := unboundedSpectralTheorem T sa
  have ht : HasDerivAt (fun r : ℝ => scale h * r) (scale h) t := by
    simpa using (hasDerivAt_id' t).const_mul (scale h)
  have hc := (D.expUnitaryGroup_hasDerivAt x (scale h * t)).scomp t ht
  rw [map_smul, real_csmul] at hc
  have hscale : (scale h : ℂ) * Complex.I = -Complex.I / (h.val : ℂ) := by
    unfold scale
    push_cast
    ring
  rw [hscale] at hc
  rw [intertwines]
  exact hc

theorem schrodinger (x : T.domain) (t : ℝ) :
    (Complex.I * (h.val : ℂ)) • deriv (fun r => evolve T sa h r (x : H)) t =
      T ⟨_, preserves_domain T sa h x t⟩ := by
  have hn : (h.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.ne'
  have hc : Complex.I * (h.val : ℂ) * (-Complex.I / (h.val : ℂ)) = 1 := by
    field_simp
    simp
  rw [(derivative T sa h x t).deriv, smul_smul, hc, one_smul]

/-- Differentiability at any one time characterizes the generator domain. -/
theorem domain_iff_differentiable (x : H) (t : ℝ) :
    x ∈ T.domain ↔ DifferentiableAt ℝ (fun r => evolve T sa h r x) t := by
  constructor
  · intro hx
    exact (derivative T sa h ⟨x, hx⟩ t).differentiableAt
  · intro hd
    apply ((unboundedSpectralTheorem T sa).mem_domain_iff_expUnitaryGroup_hasDerivAt x
      (scale h * t)).mpr
    have hu : HasDerivAt (fun r : ℝ => -h.val * r) (-h.val) (scale h * t) := by
      simpa using (hasDerivAt_id' (scale h * t)).const_mul (-h.val)
    have hf := hd.hasDerivAt.scomp_of_eq (scale h * t) hu (unscale h t).symm
    have heq : ((fun r => evolve T sa h r x) ∘ (fun r : ℝ => -h.val * r)) =
        fun r => (unboundedSpectralTheorem T sa).expUnitaryGroup r x := by
      funext r
      simp only [Function.comp_apply, evolve, rescale]
      rfl
    rw [heq] at hf
    exact ⟨_, hf⟩

/-- Compatibility of spectral dynamics with the bounded exponential, proved by
uniqueness of the bounded initial value problem on each orbit. -/
theorem agrees_bounded (A : H →L[ℂ] H) (ha : ∀ x : T.domain, T x = A (x : H))
    (x : T.domain) (t : ℝ) : evolve T sa h t (x : H) = Bounded.evolve h A t x := by
  symm
  apply Bounded.evolve_eq_of_solution h A (x : H) (ψ := fun r => evolve T sa h r (x : H))
  · intro r
    have hd := derivative T sa h x r
    rw [ha] at hd
    exact hd
  · simp

end QM.Spectral
