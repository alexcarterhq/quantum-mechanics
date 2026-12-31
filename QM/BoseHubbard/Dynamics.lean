module

public import QM.BoseHubbard.Blocks

/-!
# Finite sector evolution of the interacting system

Each symmetric k-particle space is finite dimensional. The spectral
unitary group on full Fock space decomposes exactly into bounded matrix
exponentials on these spaces, for every initial vector.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {A : Matrix ι ι ℂ}

/-- The k-th symmetric coordinate projection, continuous on the full space. -/
def component (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Space ι →L[ℂ] symmetricSector ι k :=
  (lp.evalCLM ℂ (fun k : ℕ => ↥(symmetricSector ι k)) 2 k).comp
    (fockEquivalence ι).toContinuousLinearEquiv.toContinuousLinearMap

theorem component_apply (x : Space ι) (k : ℕ) :
    (component ι k x).val = coordinates ι k x := rfl

theorem component_born (x : Space ι) (k : ℕ) :
    ‖component ι k x‖ ^ 2 = Projective.weight (numberEvent ι {(k : ℝ)}) x :=
  coordinates_born x k

/-- The finite-dimensional compressed generator. -/
def finiteHamiltonian (A : Matrix ι ι ℂ) (U : ι → ℝ) (k : ℕ) :
    symmetricSector ι k →L[ℂ] symmetricSector ι k :=
  (((block A U k).comp (symmetricSector ι k).subtype).codRestrict
    (symmetricSector ι k) (block_symmetric A U)).toContinuousLinearMap

theorem finiteHamiltonian_apply (A : Matrix ι ι ℂ) (U : ι → ℝ) (ψ : symmetricSector ι k) :
    (finiteHamiltonian A U k ψ).val = block A U k ψ.val := rfl

theorem component_action (A : Matrix ι ι ℂ) (U : ι → ℝ)
    (x : (hamiltonian A U).domain) (k : ℕ) :
    component ι k (hamiltonian A U x) = finiteHamiltonian A U k (component ι k x.val) :=
  Subtype.ext (coordinates_action A U x k)

theorem component_inner {x y : Space ι} (hx : x ∈ sector ι k) (hy : y ∈ sector ι k) :
    ⟪component ι k x, component ι k y⟫_ℂ = ⟪x,y⟫_ℂ := coordinates_inner hx hy

theorem finiteHamiltonian_symmetric (hA : A.IsHermitian) (U : ι → ℝ) (k : ℕ) :
    ∀ ψ φ : symmetricSector ι k, ⟪finiteHamiltonian A U k ψ, φ⟫_ℂ =
      ⟪ψ, finiteHamiltonian A U k φ⟫_ℂ := by
  intro ψ φ
  obtain ⟨u, rfl⟩ := (firstQuantization ι k).surjective ψ
  obtain ⟨v, rfl⟩ := (firstQuantization ι k).surjective φ
  let x : (hamiltonian A U).domain := ⟨u.val, core_le A U (sector_le_core u.property)⟩
  let y : (hamiltonian A U).domain := ⟨v.val, core_le A U (sector_le_core v.property)⟩
  change ⟪finiteHamiltonian A U k (component ι k x.val), component ι k y.val⟫_ℂ =
    ⟪component ι k x.val, finiteHamiltonian A U k (component ι k y.val)⟫_ℂ
  rw [← component_action, ← component_action,
    component_inner (sector_invariant A U x u.property) v.property,
    component_inner u.property (sector_invariant A U y v.property)]
  exact LinearPMap.IsSelfAdjoint.isSymmetric (selfAdjoint hA U) x y

/-- Spectral evolution of the full unbounded Hamiltonian. -/
def evolve (hA : A.IsHermitian) (U : ι → ℝ) (h : Hbar) (t : ℝ) : Space ι →L[ℂ] Space ι :=
  Spectral.evolve (hamiltonian A U) (selfAdjoint hA U) h t

theorem component_solves (hA : A.IsHermitian) (U : ι → ℝ) (h : Hbar)
    (x : (hamiltonian A U).domain) (k : ℕ) :
    Bounded.IsSolution h (finiteHamiltonian A U k)
      (fun t => component ι k (evolve hA U h t x.val)) := by
  intro t
  let y : (hamiltonian A U).domain :=
    ⟨_, Spectral.preserves_domain _ (selfAdjoint hA U) h x t⟩
  have hd := ((component ι k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (Spectral.derivative _ (selfAdjoint hA U) h x t)
  change HasDerivAt (fun s => component ι k (evolve hA U h s x.val))
    (component ι k ((-Complex.I / (h.val : ℂ)) • hamiltonian A U y)) t at hd
  rw [map_smul, component_action] at hd
  exact hd

private theorem bounded_component {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (T : X →ₗ.[ℂ] X) (sa : IsSelfAdjoint T) (h : Hbar)
    (P : X →L[ℂ] Y) (B : Y →L[ℂ] Y)
    (hp : ∀ x : T.domain, P (T x) = B (P x.val))
    (t : ℝ) (x : X) :
    P (Spectral.evolve T sa h t x) = Bounded.evolve h B t (P x) := by
  have hdif (x : T.domain) : Bounded.IsSolution h B (fun s => P (Spectral.evolve T sa h s x.val)) := by
    intro r
    let y : T.domain := ⟨_, Spectral.preserves_domain T sa h x r⟩
    have he := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
      (Spectral.derivative T sa h x r)
    change HasDerivAt (fun s => P (Spectral.evolve T sa h s x.val))
      (P ((-Complex.I / (h.val : ℂ)) • T y)) r at he
    rw [map_smul, hp] at he
    exact he
  let S := {z : X | P (Spectral.evolve T sa h t z) = Bounded.evolve h B t (P z)}
  have hs : IsClosed S := isClosed_eq (P.continuous.comp (Spectral.evolve T sa h t).continuous)
    ((Bounded.evolve h B t).continuous.comp P.continuous)
  have hd : (T.domain : Set X) ⊆ S := by
    intro z hz
    exact (Bounded.evolve_eq_of_solution h B (P z) (hdif ⟨z, hz⟩) (by simp) t).symm
  exact closure_minimal hd hs (sa.dense_domain x)

theorem component_evolution (hA : A.IsHermitian) (U : ι → ℝ) (h : Hbar) (t : ℝ)
    (x : Space ι) (k : ℕ) :
    component ι k (evolve hA U h t x) =
      Bounded.evolve h (finiteHamiltonian A U k) t (component ι k x) := by
  exact bounded_component (X := Space ι) (Y := symmetricSector ι k) (hamiltonian A U) (selfAdjoint hA U) h (component ι k)
    (finiteHamiltonian A U k) (fun z => component_action A U z k) t x

theorem number_projection (hA : A.IsHermitian) (U : ι → ℝ) (h : Hbar) (t : ℝ)
    (x : Space ι) {s : Set ℝ} (hs : MeasurableSet s) :
    numberEvent ι s (evolve hA U h t x) = evolve hA U h t (numberEvent ι s x) :=
  bounded_intertwiner (selfAdjoint hA U) _ ((matrix_grade Aᴴ U).event_graph hs) h t x

theorem sector_probability (hA : A.IsHermitian) (U : ι → ℝ) (h : Hbar) (t : ℝ)
    (x : Space ι) (k : ℕ) :
    Projective.weight (numberEvent ι {(k : ℝ)}) (evolve hA U h t x) =
      Projective.weight (numberEvent ι {(k : ℝ)}) x := by
  rw [Projective.weight, Projective.weight, number_projection hA U h t x
    (measurableSet_singleton _), evolve, Spectral.norm_evolve]

theorem evolves_in_sector (hA : A.IsHermitian) (U : ι → ℝ) (h : Hbar) (t : ℝ)
    {x : Space ι} (hx : x ∈ sector ι k) :
    evolve hA U h t x ∈ sector ι k := by
  rw [sector_projection, number_projection hA U h t _ (measurableSet_singleton _),
    (sector_projection _).mp hx]

end QM.BoseHubbard
end
