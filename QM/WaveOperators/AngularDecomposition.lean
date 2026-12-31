module

public import QM.WaveOperators.AngularOrthogonality
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orthogonal decomposition by angular degree in three dimensions

The radial coordinate is unrestricted. The closed sector of degree `l`
includes all magnetic modes. No choice of magnetic basis or atomic
length affects the resulting angular projections.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

namespace QM.WaveOperators.Dollard.Angular

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l m : ℕ}

/-- The whole sector of degree `l`, including all radial profiles. -/
def sector (l : ℕ) : Submodule ℂ H :=
  (⨆ P : harmonicSubmodule 3 l, PartialWave.space A P).topologicalClosure

theorem closed (l : ℕ) : IsClosed (sector A l : Set H) :=
  Submodule.isClosed_topologicalClosure _

instance (l : ℕ) : CompleteSpace (sector A l) := (closed A l).completeSpace_coe

theorem space_le (P : harmonicSubmodule 3 l) : PartialWave.space A P ≤ sector A l :=
  (le_iSup (fun Q : harmonicSubmodule 3 l => PartialWave.space A Q) P).trans
    (Submodule.le_topologicalClosure _)

theorem sector_le (l : ℕ) {L : Submodule ℂ H} (hc : IsClosed (L : Set H))
    (h : ∀ P : harmonicSubmodule 3 l, PartialWave.space A P ≤ L) : sector A l ≤ L :=
  Submodule.topologicalClosure_minimal _ (iSup_le h) hc

theorem independent (B : HydrogenAtom 3) (l : ℕ) : sector A l = sector B l := by
  unfold sector
  congr 1
  exact congrArg iSup (funext fun P => PartialWave.space_independent A P B)

theorem orthogonal (hne : l ≠ m) : sector A l ≤ (sector A m)ᗮ := by
  apply sector_le A l (sector A m).isClosed_orthogonal
  intro P
  have h : sector A m ≤ (PartialWave.space A P)ᗮ :=
    sector_le A m (PartialWave.space A P).isClosed_orthogonal
      (fun Q => PartialWave.distinct_orthogonal A Q P hne.symm)
  intro x hx
  rw [Submodule.mem_orthogonal]
  exact fun y hy => (Submodule.mem_orthogonal' _ _).mp (h hy) x hx

theorem total : (⨆ l, sector A l).topologicalClosure = ⊤ := by
  apply PartialWave.total A _ (Submodule.isClosed_topologicalClosure _)
  intro l P n
  exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem l
    (space_le A P (PartialWave.orbital_mem A P n)))

theorem hilbertSum : IsHilbertSum ℂ (fun l => ↥(sector A l))
    (fun l => (sector A l).subtypeₗᵢ) := by
  apply IsHilbertSum.mkInternal (sector A) _ (total A).ge
  intro l m hne x y
  exact (Submodule.mem_orthogonal' _ _).mp (orthogonal A hne x.property) y y.property

/-- The full angular unitary transform on three-dimensional wave functions. -/
def decompose : H ≃ₗᵢ[ℂ] lp (fun l => ↥(sector A l)) 2 :=
  (hilbertSum A).linearIsometryEquiv

/-- Projection of a physical wave function to angular degree `l`. -/
def component (l : ℕ) : H →L[ℂ] H :=
  (sector A l).subtypeL.comp ((lp.evalCLM ℂ (fun j => ↥(sector A j)) 2 l).comp
    (decompose A).toContinuousLinearEquiv.toContinuousLinearMap)

theorem component_apply (l : ℕ) (x : H) :
    component A l x = (decompose A x l : H) := rfl

theorem component_mem (l : ℕ) (x : H) : component A l x ∈ sector A l :=
  (decompose A x l).property

theorem expansion (x : H) : HasSum (fun l => component A l x) x := by
  have h := (hilbertSum A).hasSum_linearIsometryEquiv_symm (decompose A x)
  change HasSum _ ((decompose A).symm (decompose A x)) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

theorem parseval (x : H) : HasSum (fun l => ‖component A l x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (by simp) (decompose A x)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] at h
  exact h

theorem component_sector {x : H} (hx : x ∈ sector A m) (l : ℕ) :
    component A l x = if l = m then x else 0 := by
  have he : decompose A x = lp.single 2 m (⟨x,hx⟩ : sector A m) :=
    (decompose A).symm_apply_eq.mp
      ((hilbertSum A).linearIsometryEquiv_symm_apply_single ⟨x,hx⟩) |>.symm
  rw [component_apply,he,lp.single_apply]
  split_ifs with h
  · subst m
    simp
  · simp [h]

theorem component_unique {x : H} {f : ℕ → H} (hs : HasSum f x)
    (hf : ∀ m, f m ∈ sector A m) (l : ℕ) : component A l x = f l := by
  have h := hs.mapL (component A l)
  simp_rw [component_sector A (hf _) l] at h
  apply h.unique
  convert hasSum_ite_eq' l (f l) using 1
  funext m
  by_cases he : l = m <;> simp [he]

theorem component_independent (B : HydrogenAtom 3) (l : ℕ) :
    component A l = component B l := by
  ext x : 1
  exact component_unique A (expansion B x)
    (fun m => (independent A B m).symm ▸ component_mem B m x) l

end QM.WaveOperators.Dollard.Angular
