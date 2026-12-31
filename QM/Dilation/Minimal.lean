module

public import QM.Dilation.Basic

/-!
# Reducing a finite Naimark dilation to its generated subspace

The closed span of the measured vectors is invariant under each pointer
projection and contains the prepared states. Restricting to this subspace
removes every component that is invisible in the preparation and readout.
-/

@[expose] public section
noncomputable section
namespace QM.Dilation.Realization

open ContinuousLinearMap
open scoped InnerProductSpace

variable {ι H K : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : Observable ι H} (R : Realization M K)

def generated : Submodule ℂ K :=
  Submodule.span ℂ (Set.range fun p : ι × H => R.P.event p.1 (R.V p.2))

theorem orthogonal_iff (y : K) :
    y ∈ R.generatedᗮ ↔ ∀ i x, ⟪R.P.event i (R.V x), y⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · exact fun h i x => h _ (Submodule.subset_span ⟨(i, x), rfl⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨i, x⟩, rfl⟩ := hz
      exact h i x
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

abbrev carrier := R.generatedᗮᗮ

theorem carrier_eq : R.carrier = R.generated.topologicalClosure :=
  R.generated.orthogonal_orthogonal_eq_closure

theorem prepared_mem (x : H) : R.V x ∈ R.carrier := by
  apply R.generated.le_orthogonal_orthogonal
  have h : (∑ i, R.P.event i) (R.V x) ∈ R.generated := by
    rw [_root_.sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(i, x), rfl⟩
  rw [R.P.complete] at h
  exact h

theorem perpendicular_invariant (i : ι) (y : K) (hy : y ∈ R.generatedᗮ) :
    R.P.event i y ∈ R.generatedᗮ := by
  apply (R.orthogonal_iff _).mpr
  intro j x
  have hs := isSelfAdjoint_iff_isSymmetric.mp (R.P.projection i).isSelfAdjoint
  refine (hs (R.P.event j (R.V x)) y).symm.trans ?_
  change ⟪(R.P.event i * R.P.event j) (R.V x), y⟫_ℂ = 0
  by_cases hij : i = j
  · subst j
    rw [(R.P.projection i).isIdempotentElem.eq]
    exact (R.orthogonal_iff _).mp hy i x
  · rw [R.P.orthogonal i j hij, zero_apply, inner_zero_left]

theorem invariant (i : ι) (y : K) (hy : y ∈ R.carrier) : R.P.event i y ∈ R.carrier := by
  apply (R.generatedᗮ.mem_orthogonal _).mpr
  intro z hz
  have hs := isSelfAdjoint_iff_isSymmetric.mp (R.P.projection i).isSelfAdjoint
  refine (hs z y).symm.trans ?_
  exact (R.generatedᗮ.mem_orthogonal y).mp hy _ (R.perpendicular_invariant i z hz)

def restriction (i : ι) : R.carrier →L[ℂ] R.carrier := (R.P.event i).restrict (R.invariant i)

def reducedFamily : Projective.Family ι R.carrier where
  event := R.restriction
  projection i := by
    refine ⟨?_, isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
    · apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (DFunLike.congr_fun (R.P.projection i).isIdempotentElem.eq x.val)
    · exact fun x y => isSelfAdjoint_iff_isSymmetric.mp (R.P.projection i).isSelfAdjoint x.val y.val
  orthogonal i j h := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (R.P.orthogonal i j h) x.val)
  complete := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [_root_.sum_apply, Submodule.coe_sum]
    change ∑ i, R.P.event i x.val = x.val
    rw [← _root_.sum_apply, R.P.complete, one_apply_eq_self]

def reduced : Realization M R.carrier where
  V := R.V.codRestrict _ R.prepared_mem
  P := R.reducedFamily
  compression i := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [comp_apply, comp_apply, adjoint_inner_right, ← R.compress_apply i x, adjoint_inner_right]
    rfl

/-- Minimality means the closed linear span of all projected inputs is total. -/
def Minimal : Prop := R.generated.topologicalClosure = ⊤

theorem reduced_minimal : R.reduced.Minimal := by
  have hz : R.reduced.generatedᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    have hv : y.val ∈ R.generatedᗮ := (R.orthogonal_iff _).mpr ((R.reduced.orthogonal_iff _).mp hy)
    exact Subtype.ext (inner_self_eq_zero.mp ((R.generatedᗮ.mem_orthogonal _).mp y.property y.val hv))
  rw [Minimal, ← Submodule.orthogonal_orthogonal_eq_closure, hz]
  simp

end QM.Dilation.Realization
