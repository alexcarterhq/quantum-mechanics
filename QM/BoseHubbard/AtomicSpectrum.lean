module

public import QM.BoseHubbard.AtomicMultiplicity
public import QM.Wave.Spectrum

/-!
# Ground energy and first excitation of the atomic-limit Hamiltonian

The gap is a gap of the full spectrum. Every spectral point is either
at the bottom or separated from it by at least the nearer particle
or hole cost. A defect on just one site attains that cost.
-/

@[expose] public section
noncomputable section
namespace QM.BoseHubbard

open Boson
open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology Matrix

namespace Atomic

variable {ι : Type*} [Fintype ι] {u μ E : ℝ} {n : ℕ}

theorem level_point (u μ : ℝ) (m : Occupation ι) :
    (level u μ m : ℂ) ∈ (grand ι u μ).pointSpectrum := by
  rw [Wave.mem_pointSpectrum_iff]
  exact ⟨⟨_, ket_mem u μ m⟩, ket_orthonormal.ne_zero m, ket_action _ _ _⟩

theorem level_spectral (u μ : ℝ) (m : Occupation ι) :
    (level u μ m : ℂ) ∈ (grand ι u μ).spectrum :=
  (grand ι u μ).pointSpectrum_subset_spectrum (level_point _ _ _)

theorem spectrum_separation (hu : 0 ≤ u) (hc : Cell u μ n) {z : ℂ}
    (hz : z ∈ (grand ι u μ).spectrum) :
    z.re = base ι u μ n ∨ base ι u μ n + excitation u μ n ≤ z.re := by
  let S := {w : ℂ | w.re = base ι u μ n} ∪
    {w : ℂ | base ι u μ n + excitation u μ n ≤ w.re}
  have hs : IsClosed S := (isClosed_eq Complex.continuous_re continuous_const).union
    (isClosed_le continuous_const Complex.continuous_re)
  have hh : (grand ι u μ).spectrum ⊆ S := by
    rw [grand, diagonal, Wave.EnergyBasis.spectrum_eq_closure]
    refine closure_minimal ?_ hs
    rintro _ ⟨m, rfl⟩
    change (level u μ m : ℂ).re = _ ∨ _ ≤ (level u μ m : ℂ).re
    rw [Complex.ofReal_re]
    by_cases hm : m = filled ι n
    · exact Or.inl (congrArg _ hm)
    exact Or.inr (level_gap hu hc hm)
  exact hh hz

theorem ground (ι : Type*) [Fintype ι] (hu : 0 ≤ u) (hc : Cell u μ n) :
    IsLeast {r : ℝ | (r : ℂ) ∈ (grand ι u μ).spectrum} (base ι u μ n) := by
  refine ⟨level_spectral u μ (filled ι n), ?_⟩
  intro r hr
  have hn : 0 ≤ excitation u μ n := by
    by_cases he : n = 0
    · subst n
      exact neg_nonneg.mpr (vacuum_cell.mp hc)
    rw [excitation, ite_eq_right he]
    exact le_min (sub_nonneg.mpr hc.1) (sub_nonneg.mpr (hc.2.resolve_left he))
  rcases spectrum_separation hu hc (z := (r : ℂ)) hr with h | h
  · exact h.ge
  exact (le_add_of_nonneg_right hn).trans h

theorem first_excitation (ι : Type*) [Fintype ι] [Nonempty ι] (hu : 0 ≤ u)
    (hi : Interior u μ n) :
    IsLeast {r : ℝ | (r : ℂ) ∈ (grand ι u μ).spectrum ∧ base ι u μ n < r}
      (base ι u μ n + excitation u μ n) := by
  constructor
  · obtain ⟨m, _, he⟩ := gap_attained (ι := ι) u μ n
    exact ⟨he ▸ level_spectral u μ m, lt_add_of_pos_right _ (excitation_pos hi)⟩
  rintro r ⟨hr, hl⟩
  exact (spectrum_separation hu hi.cell hr).resolve_left hl.ne'

end Atomic

end QM.BoseHubbard
end
