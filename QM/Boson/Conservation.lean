module

public import QM.Boson.Algebra
public import QM.Wave.EnergyDynamics

/-!
# Conservation of all particle-number probabilities

A formal zero commutator on a dense set is not assumed to imply strong
commutation. We instead prove that each number event preserves the exact
operator domain and intertwines the closed Hamiltonian. Strong solution
uniqueness and continuity then apply to every initial state.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open MeasureTheory PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

section Intertwining

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {T : X →ₗ.[ℂ] X}

/-- A bounded map preserving the generator graph commutes with the group. -/
theorem bounded_intertwiner (hT : IsSelfAdjoint T) (P : X →L[ℂ] X)
    (hp : ∀ x : T.domain, ∃ hx : P x.val ∈ T.domain, T ⟨_, hx⟩ = P (T x))
    (h : Hbar) (t : ℝ) (x : X) :
    P (Spectral.evolve T hT h t x) = Spectral.evolve T hT h t (P x) := by
  choose hm he using hp
  let U := Spectral.evolve T hT h
  let D := {v : X | P (U t v) = U t (P v)}
  have closed : IsClosed D := isClosed_eq (P.continuous.comp (U t).continuous)
    ((U t).continuous.comp P.continuous)
  have hs : (T.domain : Set X) ⊆ D := by
    intro v hv
    let y : T.domain := ⟨v, hv⟩
    let z : T.domain := ⟨P v, hm y⟩
    have h₁ : Spectral.IsSolution h T (fun r => P (U r v)) := by
      let w : ℝ → T.domain := fun r => ⟨U r v, Spectral.preserves_domain T hT h y r⟩
      refine ⟨fun r => hm (w r), fun r => ?_⟩
      have hd := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        (Spectral.derivative T hT h y r)
      change HasDerivAt (fun t => P (U t v)) (P ((-Complex.I / (h.val : ℂ)) • T (w r))) r at hd
      rw [map_smul, ← he] at hd
      exact hd
    have h₂ : Spectral.IsSolution h T (fun r => U r (P v)) :=
      ⟨Spectral.preserves_domain T hT h z, Spectral.derivative T hT h z⟩
    exact congrFun (Spectral.solution_unique h T (LinearPMap.IsSelfAdjoint.isSymmetric hT)
      h₁ h₂ (by simp [U])) t
  exact closure_minimal hs closed (hT.dense_domain x)

end Intertwining

variable {ι : Type*} [Fintype ι]

/-- The spectral projector of total number onto a Borel event. -/
def numberEvent (ι : Type*) [Fintype ι] (s : Set ℝ) : Space ι →L[ℂ] Space ι :=
  Spectral.event (number ι) number_selfAdjoint s

theorem numberEvent_projection (s : Set ℝ) : IsStarProjection (numberEvent ι s) :=
  Spectral.event_projection _ _ _

open scoped Classical in
theorem numberEvent_apply {s : Set ℝ} (hs : MeasurableSet s) (x : Space ι)
    (n : Occupation ι) :
    numberEvent ι s x n = if (grade n : ℝ) ∈ s then x n else 0 := by
  exact (energyBasis (fun n => grade n)).event_coefficient hs x n

open scoped Classical in
theorem Homogeneous.event_row {B : CoreOp ι} (hb : Homogeneous B 0 0)
    {s : Set ℝ} (hs : MeasurableSet s) (x : Space ι) (n : Occupation ι) :
    row B (numberEvent ι s x) n = if (grade n : ℝ) ∈ s then row B x n else 0 := by
  by_cases hn : (grade n : ℝ) ∈ s
  · rw [ite_eq_left hn, row, row, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro m
    by_cases hm : (B (e n) : Space ι) m = 0
    · rw [hm, inner_zero_left, inner_zero_left]
    have hg : grade m = grade n := hb n m hm
    rw [numberEvent_apply hs, hg, ite_eq_left hn]
  rw [ite_eq_right hn, row, lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro m
  by_cases hm : (B (e n) : Space ι) m = 0
  · rw [hm, inner_zero_left]
  have hg : grade m = grade n := hb n m hm
  rw [numberEvent_apply hs, hg, ite_eq_right hn, inner_zero_right]

/-- The event commutation statement already holds on the exact graph. -/
theorem Homogeneous.event_graph {B : CoreOp ι} (hb : Homogeneous B 0 0)
    {s : Set ℝ} (hs : MeasurableSet s) (x : (maximalAdjoint B).domain) :
    ∃ hx : numberEvent ι s x.val ∈ (maximalAdjoint B).domain,
      maximalAdjoint B ⟨_, hx⟩ = numberEvent ι s (maximalAdjoint B x) := by
  have he : row B (numberEvent ι s x.val) = ⇑(numberEvent ι s (maximalAdjoint B x)) := by
    funext n
    rw [hb.event_row hs, numberEvent_apply hs, maximal_apply]
  have hx : numberEvent ι s x.val ∈ (maximalAdjoint B).domain := by
    rw [maximal_domain_iff, he]
    exact lp.memℓp _
  refine ⟨hx, lp.ext (funext fun n => ?_)⟩
  exact (maximal_apply B ⟨_, hx⟩ n).trans (congrFun he n)

variable [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem dGamma_number_event (hA : A.IsHermitian) (h : Hbar) (t : ℝ)
    (x : Space ι) {s : Set ℝ} (hs : MeasurableSet s) :
    numberEvent ι s (Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t x) =
      Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (numberEvent ι s x) :=
  bounded_intertwiner (dGamma_selfAdjoint hA) _
    ((dGammaCore_grade A.conjTranspose).event_graph hs) h t x

theorem dGamma_sector_probability (hA : A.IsHermitian) (h : Hbar) (t : ℝ)
    (x : Space ι) (k : ℕ) :
    Projective.weight (numberEvent ι {(k : ℝ)})
      (Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t x) =
      Projective.weight (numberEvent ι {(k : ℝ)}) x := by
  rw [Projective.weight, Projective.weight, dGamma_number_event hA h t x
    (measurableSet_singleton _), Spectral.norm_evolve]

/-- The probability law of total particle count is constant in time.
There is no domain condition on the normalized initial vector. -/
theorem number_law_conserved (hA : A.IsHermitian) (h : Hbar) (t : ℝ)
    (x : Space ι) (hx : ‖x‖ = 1) :
    Spectral.energyLaw (number ι) number_selfAdjoint
      (Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t x)
      ((Spectral.norm_evolve _ _ _ _ _).trans hx) =
    Spectral.energyLaw (number ι) number_selfAdjoint x hx := by
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  change (Spectral.resolution (number ι) number_selfAdjoint).diagonalMeasure _ s =
    (Spectral.resolution (number ι) number_selfAdjoint).diagonalMeasure _ s
  rw [WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hs]
  change ENNReal.ofReal (‖numberEvent ι s _‖ ^ 2) = ENNReal.ofReal (‖numberEvent ι s x‖ ^ 2)
  rw [dGamma_number_event hA h t x hs, Spectral.norm_evolve]

end QM.Boson
end
