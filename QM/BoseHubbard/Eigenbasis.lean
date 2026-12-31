module

public import QM.BoseHubbard.Dynamics
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# A complete energy basis for the interacting system

Diagonalize each symmetric finite-particle space separately. Inject
each resulting eigenvector into the Hilbert direct sum and transport
it to the occupation representation. The first label of a mode is
its total particle number, the second resolves the entire block
including repeated eigenvalues.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Spectrum

abbrev Slot (ι : Type*) [Fintype ι] (k : ℕ) := Fin (Module.finrank ℂ (symmetricSector ι k))

abbrev Index (ι : Type*) [Fintype ι] := Σ k : ℕ, Slot ι k

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
  (hA : A.IsHermitian) (U : ι → ℝ)

include hA in
theorem symmetric (k : ℕ) : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(symmetricSector ι k))
    (finiteHamiltonian A U k).toLinearMap :=
  finiteHamiltonian_symmetric hA U k

def eigenbasis (k : ℕ) : OrthonormalBasis (Slot ι k) ℂ (symmetricSector ι k) :=
  (symmetric hA U k).eigenvectorBasis rfl

def level (i : Index ι) : ℝ := (symmetric hA U i.1).eigenvalues rfl i.2

theorem eigenbasis_apply (k : ℕ) (a : Slot ι k) :
    finiteHamiltonian A U k (eigenbasis hA U k a) =
      (level hA U ⟨k,a⟩ : ℂ) • eigenbasis hA U k a :=
  (symmetric hA U k).apply_eigenvectorBasis rfl a

def mode (i : Index ι) : Space ι :=
  (fockEquivalence ι).symm (lp.single 2 i.1 (eigenbasis hA U i.1 i.2))

theorem mode_component (k : ℕ) (a : Slot ι k) :
    component ι k (mode hA U ⟨k,a⟩) = eigenbasis hA U k a := by
  change fockEquivalence ι ((fockEquivalence ι).symm _) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.single_apply_self]

theorem mode_component_ne {k j : ℕ} (hj : j ≠ k) (a : Slot ι k) :
    component ι j (mode hA U ⟨k,a⟩) = 0 := by
  change fockEquivalence ι ((fockEquivalence ι).symm _) j = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.single_apply, Pi.single_eq_of_ne hj]

theorem mode_inner (k : ℕ) (a : Slot ι k) (x : Space ι) :
    ⟪mode hA U ⟨k,a⟩, x⟫_ℂ = ⟪eigenbasis hA U k a, component ι k x⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := Space ι) (E' := SymmetricFock ι)
    (fockEquivalence ι), mode, LinearIsometryEquiv.apply_symm_apply,
    lp.inner_single_left]
  rfl

theorem orthonormal : Orthonormal ℂ (mode hA U) := by
  rw [orthonormal_iff_ite]
  rintro ⟨k,a⟩ ⟨j,b⟩
  rw [mode_inner]
  by_cases h : k = j
  · subst j
    rw [mode_component, OrthonormalBasis.inner_eq_ite]
    simp
  rw [mode_component_ne hA U h, inner_zero_right]
  exact (ite_eq_right (fun he => h (congrArg Sigma.fst he))).symm

theorem complete : (Submodule.span ℂ (Set.range (mode hA U)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz (k : ℕ) (a : Slot ι k) :
      ⟪eigenbasis hA U k a, component ι k x⟫_ℂ = 0 := by
    rw [← mode_inner]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self _))
  apply (fockEquivalence ι).injective
  rw [map_zero]
  apply lp.ext
  funext k
  change component ι k x = 0
  rw [← (eigenbasis hA U k).sum_repr' (component ι k x)]
  simp only [hz, zero_smul, Finset.sum_const_zero]

def system : Wave.EnergyBasis (Index ι) (Space ι) where
  modes := HilbertBasis.mkOfOrthogonalEqBot (orthonormal hA U) (complete hA U)
  level := level hA U

@[simp] theorem system_modes (i : Index ι) : (system hA U).modes i = mode hA U i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal hA U) (complete hA U)) i

@[simp] theorem system_level (i : Index ι) : (system hA U).level i = level hA U i := rfl

theorem mode_graph (i : Index ι) :
    (mode hA U i, (level hA U i : ℂ) • mode hA U i) ∈ (hamiltonian A U).graph := by
  obtain ⟨k, a⟩ := i
  rw [graph_blocks]
  intro j
  have he : component ι j ((level hA U ⟨k,a⟩ : ℂ) • mode hA U ⟨k,a⟩) =
      finiteHamiltonian A U j (component ι j (mode hA U ⟨k,a⟩)) := by
    rw [map_smul]
    by_cases hj : j = k
    · subst j
      rw [mode_component, eigenbasis_apply hA]
    rw [mode_component_ne hA U hj, smul_zero, map_zero]
  exact congrArg Subtype.val he

end Spectrum

end QM.BoseHubbard
end
