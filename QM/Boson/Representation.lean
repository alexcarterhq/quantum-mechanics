module

public import QM.Boson.Transition

/-!
# The propagator is the unitary lift

At any time, second quantization of the one-body exponential agrees with
spectral evolution for the full closed many-body Hamiltonian. In
particular the permanent formula applies to that spectral evolution.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the one-body propagator in the mode basis. -/
def orbitalMatrix (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
    (Bounded.evolve h (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) t)

theorem orbitalMatrix_action (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ) :
    (orbitalMatrix h A t).mulVec = orbitalEvolution h A t := by
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  funext u
  change (L (L.symm (Bounded.evolve h (L A) t)) (WithLp.toLp 2 u)).ofLp = _
  rw [L.apply_symm_apply]
  rfl

variable {A : Matrix ι ι ℂ}

theorem orbitalMatrix_unitary (hA : A.IsHermitian) (h : Hbar) (t : ℝ) :
    (orbitalMatrix h A t)ᴴ * orbitalMatrix h A t = 1 ∧
    orbitalMatrix h A t * (orbitalMatrix h A t)ᴴ = 1 := by
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hu := Unitary.mem_iff.mp (Bounded.unitary_evolve h (L A) (IsSelfAdjoint.map L hA) t)
  have hl : star (orbitalMatrix h A t) * orbitalMatrix h A t = 1 := by
    apply L.injective
    change L (star (orbitalMatrix h A t) * orbitalMatrix h A t) = L 1
    rw [map_mul L, map_star L, map_one L, orbitalMatrix, L.apply_symm_apply]
    exact hu.1
  have hr : orbitalMatrix h A t * star (orbitalMatrix h A t) = 1 := by
    apply L.injective
    change L (orbitalMatrix h A t * star (orbitalMatrix h A t)) = L 1
    rw [map_mul L, map_star L, map_one L, orbitalMatrix, L.apply_symm_apply]
    exact hu.2
  exact ⟨hl, hr⟩

/-- Identity of continuous operators on the whole Hilbert space. -/
theorem evolve_eq_gamma (hA : A.IsHermitian) (h : Hbar) (t : ℝ) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t =
      (gamma (orbitalMatrix_unitary hA h t).1).toContinuousLinearMap := by
  apply gamma_unique
  intro l
  rw [orbitalMatrix_action, evolve_prepare hA]

theorem evolve_eq_unitary (hA : A.IsHermitian) (h : Hbar) (t : ℝ) (x : Space ι) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t x =
      gammaUnitary (orbitalMatrix_unitary hA h t).1 (orbitalMatrix_unitary hA h t).2 x := by
  rw [evolve_eq_gamma hA]
  rfl

theorem evolve_permanent {k : ℕ} (hA : A.IsHermitian) (h : Hbar) (t : ℝ) (r c : Fin k → ι) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (ket (occupancy c)) (occupancy r) =
      ((orbitalMatrix h A t).submatrix r c).permanent /
        (normalizer (occupancy r) * normalizer (occupancy c)) := by
  rw [evolve_eq_gamma hA]
  exact permanent_amplitude (orbitalMatrix_unitary hA h t).1 r c

theorem evolve_permanent_probability {k : ℕ} (hA : A.IsHermitian) (h : Hbar)
    (t : ℝ) (r c : Fin k → ι) :
    ‖Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t
      (ket (occupancy c)) (occupancy r)‖ ^ 2 =
      ‖((orbitalMatrix h A t).submatrix r c).permanent‖ ^ 2 /
      ((multiplicity (occupancy r) : ℝ) * multiplicity (occupancy c)) := by
  rw [evolve_eq_gamma hA]
  exact permanent_probability (orbitalMatrix_unitary hA h t).1 r c

end QM.Boson
end
