module

public import QM.Adiabatic.Frame
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring

/-!
# The two instantaneous eigenvalues and their separation
-/

@[expose] public section
noncomputable section
namespace QM.Adiabatic

open Spin

theorem eigenvalue_iff (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) (z : ℂ) :
    (∃ v : Space, v ≠ 0 ∧ hamiltonian h ω Ω t v = z • v) ↔
      z = -(energy h ω : ℂ) ∨ z = (energy h ω : ℂ) := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hs := congrArg (fun A : Op => A v) (hamiltonian_square h ω Ω t)
    change hamiltonian h ω Ω t (hamiltonian h ω Ω t v) = (energy h ω : ℂ) ^ 2 • v at hs
    rw [he, map_smul, he, smul_smul, ← sq, smul_left_inj hv] at hs
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).symm
  · rintro (rfl | rfl)
    · exact ⟨frame Ω t down, norm_ne_zero_iff.mp (by simp),
        (ground_eigenspace h hw Ω t _).mp (moving_ground Ω t)⟩
    · exact ⟨frame Ω t initial, norm_ne_zero_iff.mp (by simp),
        (excited_eigenspace h hw Ω t _).mp (moving_excited Ω t)⟩

/-- Full spectrum in the Banach algebra of continuous complex endomorphisms. -/
theorem instantaneous_spectrum (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) :
    spectrum ℂ (hamiltonian h ω Ω t) = {-(energy h ω : ℂ), (energy h ω : ℂ)} := by
  ext z
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Set.mem_insert_iff, Set.mem_singleton_iff, ← eigenvalue_iff h hw Ω t]
  constructor
  · intro he
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hn, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr hv, hn⟩

theorem energy_gap (h : Hbar) {ω : ℝ} (hw : 0 < ω) :
    dist (energy h ω : ℂ) (-(energy h ω : ℂ)) = h.val * ω := by
  rw [dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (add_pos (energy_pos h hw) (energy_pos h hw)), energy]
  ring

theorem spectral_gap (h : Hbar) {ω : ℝ} (hw : 0 < ω) (Ω t : ℝ) {a b : ℂ}
    (ha : a ∈ spectrum ℂ (hamiltonian h ω Ω t))
    (hb : b ∈ spectrum ℂ (hamiltonian h ω Ω t)) (hne : a ≠ b) :
    dist a b = h.val * ω ∧ 0 < h.val * ω := by
  refine ⟨?_, mul_pos h.property hw⟩
  rw [instantaneous_spectrum h hw, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · rw [dist_comm, energy_gap h hw]
  · exact energy_gap h hw
  · exact (hne rfl).elim

end QM.Adiabatic
end
