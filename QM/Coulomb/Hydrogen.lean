module

public import QM.Coulomb.Operator
public import QM.Energy
public import Physlib.QuantumMechanics.Hydrogen.Rydberg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hydrogen on L² of three-dimensional space

The integer n starts at zero. The principal quantum number is n + 1.
We exhibit subspaces of dimension (n + 1)², a lower bound on multiplicity.
No completeness of these eigenstates in the continuous part is asserted.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics Constants MeasureTheory
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

/-- The Hamiltonian is the closure of the Coulomb differential expression on Schwartz space. -/
abbrev hamiltonian := H.hamiltonianOperator.closure

/-- The same ħ enters the kinetic energy and time evolution. -/
def propagator (t : ℝ) : SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3 :=
  Spectral.evolve (hamiltonian H) (closure_self_adjoint H) ℏ t

theorem group : Spectral.IsPropagator (propagator H) :=
  Spectral.propagator ℏ (hamiltonian H) (closure_self_adjoint H)

theorem initial_value (x : (hamiltonian H).domain) :
    ∃! ψ, Spectral.IsSolution ℏ (hamiltonian H) ψ ∧ ψ 0 = (x : SpaceDHilbertSpace 3) :=
  Spectral.existsUnique_solution ℏ (hamiltonian H) (closure_self_adjoint H) x

theorem energy_formula (n : ℕ) :
    H.energyLevel n = -H.rydbergEnergy / ((n : ℝ) + 1) ^ 2 := by
  rw [HydrogenAtom.energyLevel_eq, HydrogenAtom.levelIndex_eq]
  norm_num

theorem energy_negative (hk : 0 < H.k) (n : ℕ) : H.energyLevel n < 0 := by
  rw [energy_formula]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (H.rydbergEnergy_pos hk.ne')) (by positivity)

/-- The gap is three quarters of a Rydberg. This is an energy difference,
without any hypothesis on radiation or interaction with an external field. -/
theorem first_gap :
    H.energyLevel 1 - H.energyLevel 0 = 3 * H.m * H.k ^ 2 / (8 * (ℏ : ℝ) ^ 2) := by
  rw [energy_formula, energy_formula, HydrogenAtom.rydbergEnergy_eq]
  push_cast
  ring

/-- The L² adjoint eigenvectors of PhyslibAlpha lie in the unique self-adjoint
extension. This step uses essential self-adjointness on the original domain. -/
theorem bound_subspace (hk : 0 < H.k) (n : ℕ) :
    ∃ V : Submodule ℂ (SpaceDHilbertSpace 3), Module.finrank ℂ V = (n + 1) ^ 2 ∧
      ∀ v ∈ V, ∃ hv : v ∈ (hamiltonian H).domain,
        hamiltonian H ⟨v, hv⟩ = (H.energyLevel n : ℂ) • v := by
  have h := PhyslibAlpha.Hydrogen.exists_finrank_eigenvectors_adjoint_three_complex H hk n
  rw [adjoint_eq_closure H] at h
  exact h

theorem levels_orthogonal (hk : 0 < H.k) {n m : ℕ} (hne : n ≠ m)
    (v w : (hamiltonian H).domain)
    (hv : hamiltonian H v = (H.energyLevel n : ℂ) • (v : SpaceDHilbertSpace 3))
    (hw : hamiltonian H w = (H.energyLevel m : ℂ) • (w : SpaceDHilbertSpace 3)) :
    ⟪(v : SpaceDHilbertSpace 3), (w : SpaceDHilbertSpace 3)⟫_ℂ = 0 := by
  have hs : (hamiltonian H).IsSymmetric :=
    LinearPMap.IsSelfAdjoint.isSymmetric (closure_self_adjoint H)
  have hij := hs v w
  rw [hv, hw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hij
  have he : (H.energyLevel n : ℂ) - (H.energyLevel m : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun e => hne ((H.energyLevel_strictMono (by decide) hk.ne').injective
      (Complex.ofReal_injective e)))
  exact (mul_eq_zero.mp (by rw [sub_mul, hij, sub_self] :
    ((H.energyLevel n : ℂ) - (H.energyLevel m : ℂ)) *
      ⟪(v : SpaceDHilbertSpace 3), (w : SpaceDHilbertSpace 3)⟫_ℂ = 0)).resolve_left he

/-- Every exhibited subspace evolves by a common phase. -/
theorem stationary_subspace (hk : 0 < H.k) (n : ℕ) :
    ∃ V : Submodule ℂ (SpaceDHilbertSpace 3), Module.finrank ℂ V = (n + 1) ^ 2 ∧
      ∀ v ∈ V, ∀ t : ℝ, propagator H t v = Spectral.phase ℏ (H.energyLevel n) t • v := by
  obtain ⟨V, dim, he⟩ := bound_subspace H hk n
  refine ⟨V, dim, fun v hv t => ?_⟩
  obtain ⟨hdom, heq⟩ := he v hv
  exact Spectral.evolve_eigenvector (hamiltonian H) (closure_self_adjoint H) ℏ
    ⟨v, hdom⟩ (H.energyLevel n) heq t

/-- For every Bohr level there is a normalized preparation whose energy
measurement is a point mass at that level at every time. -/
theorem sharp_spectrum_line (hk : 0 < H.k) (n : ℕ) :
    ∃ v : SpaceDHilbertSpace 3, ‖v‖ = 1 ∧
      ∀ t : ℝ, ∃ hn : ‖propagator H t v‖ = 1,
        (Spectral.energyLaw (hamiltonian H) (closure_self_adjoint H)
          (propagator H t v) hn : Measure ℝ) =
            Measure.dirac (-H.rydbergEnergy / ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨V, dim, he⟩ := bound_subspace H hk n
  have : Nontrivial V := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℂ V by rw [dim]; positivity)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let w : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hwn : ‖(w : SpaceDHilbertSpace 3)‖ = 1 := by
    change ‖w‖ = 1
    simp only [w, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨w, hwn, fun t => ⟨(Spectral.norm_evolve (hamiltonian H)
    (closure_self_adjoint H) ℏ t w).trans hwn, ?_⟩⟩
  unfold propagator
  rw [Spectral.law_conserved _ _ _ _ _ hwn, ← energy_formula H n]
  exact (Spectral.law_dirac_iff _ _ _ _ _).mpr (he w w.property)

end QM.Coulomb
