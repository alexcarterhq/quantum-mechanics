module

public import QM.Coulomb.Quantization
import Mathlib.Tactic.Positivity

/-!
# Exact spinless degeneracy of the three-dimensional hydrogen atom

The explicitly constructed harmonics span the full eigenspace in L².
Counting complex dimensions gives the square of the principal quantum number.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

/-- The eigenspace in the physical Hilbert space, retaining the domain condition. -/
def eigenspace (E : ℝ) : Submodule ℂ (SpaceDHilbertSpace 3) where
  carrier := {x | ∃ hx : x ∈ (hamiltonian H).domain, hamiltonian H ⟨x,hx⟩ = (E : ℂ) • x}
  zero_mem' := ⟨zero_mem _, by rw [smul_zero]; exact LinearPMap.map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨add_mem hx hy, ?_⟩
    rw [smul_add, ← ex, ← ey]
    exact LinearPMap.map_add _ ⟨_,hx⟩ ⟨_,hy⟩
  smul_mem' := by
    rintro c x ⟨hx,ex⟩
    refine ⟨Submodule.smul_mem _ c hx, ?_⟩
    rw [smul_comm, ← ex]
    exact LinearPMap.map_smul _ _ ⟨_,hx⟩

theorem mem_eigenspace_iff {x : SpaceDHilbertSpace 3} {E : ℝ} :
    x ∈ eigenspace H E ↔
      ∃ hx : x ∈ (hamiltonian H).domain, hamiltonian H ⟨x,hx⟩ = (E : ℂ) • x := Iff.rfl

/-- The complex span of the real harmonic-polynomial modes at one level. -/
def modeSpan (hk : 0 < H.k) (n : ℕ) : Submodule ℂ (SpaceDHilbertSpace 3) :=
  Submodule.span ℂ (Set.range (boundStateMapHS H (by decide) hk n))

theorem modeSpan_le (hk : 0 < H.k) (n : ℕ) :
    modeSpan H hk n ≤ eigenspace H (H.energyLevel n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P,rfl⟩
  exact mode_eigen H hk n P

instance modeSpan_finite (hk : 0 < H.k) (n : ℕ) : FiniteDimensional ℂ (modeSpan H hk n) := by
  apply Module.finite_of_finrank_pos
  unfold modeSpan
  rw [finrank_span_range_boundStateMapHS_three]
  positivity

theorem eigenspace_eq_modes (hk : 0 < H.k) (n : ℕ) :
    eigenspace H (H.energyLevel n) = modeSpan H hk n := by
  have hi : (modeSpan H hk n)ᗮ ⊓ eigenspace H (H.energyLevel n) = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨ho,hx,he⟩
    apply (Submodule.mem_bot ℂ).mpr
    refine no_hidden_state H hk ⟨u,hx⟩ he ?_
    intro m hm P
    have hmn := (H.energyLevel_strictMono (by decide) hk.ne').injective hm
    subst m
    exact (Submodule.mem_orthogonal _ _).mp ho _ (Submodule.subset_span ⟨P,rfl⟩)
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (modeSpan_le H hk n)
  rw [hi, sup_bot_eq] at h
  exact h.symm

/-- Exact complex multiplicity. The first level is indexed by n = 0. -/
theorem multiplicity (hk : 0 < H.k) (n : ℕ) :
    Module.finrank ℂ (eigenspace H (H.energyLevel n)) = (n + 1) ^ 2 := by
  rw [eigenspace_eq_modes H hk n]
  exact finrank_span_range_boundStateMapHS_three H hk n

theorem eigenspace_finite (hk : 0 < H.k) (n : ℕ) :
    FiniteDimensional ℂ (eigenspace H (H.energyLevel n)) := by
  rw [eigenspace_eq_modes H hk n]
  infer_instance

theorem ground_simple (hk : 0 < H.k) :
    Module.finrank ℂ (eigenspace H (-H.rydbergEnergy)) = 1 := by
  rw [← energy_zero_level H, multiplicity H hk]
  rfl

theorem eigenspace_eq_bot (hk : 0 < H.k) {E : ℝ} (h : E ∉ Set.range H.energyLevel) :
    eigenspace H E = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx,he⟩
  exact (Submodule.mem_bot ℂ).mpr (no_hidden_state H hk ⟨x,hx⟩ he fun n hn => (h ⟨n,hn⟩).elim)

end QM.Coulomb
