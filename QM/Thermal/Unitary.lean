module

public import QM.Thermal.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary work and passivity

An isolated drive changes the Hamiltonian from H to K. Work is positive
when energy is supplied to the system. The initial state is canonical and
the final state need not be in equilibrium. No quasistatic assumption is
made about the unitary.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev Drive (d : Type*) [Fintype d] [DecidableEq d] := Matrix.unitaryGroup d ℂ

def drive (U : Drive d) (ρ : MState d) : MState d where
  M := ρ.M.conj U.val
  nonneg := HermitianMat.conj_nonneg _ ρ.nonneg
  tr := by rw [HermitianMat.trace_conj_unitary, ρ.tr]

theorem drive_matrix (U : Drive d) (ρ : MState d) : (drive U ρ).M = ρ.M.conj U.val := rfl

theorem drive_undo (U : Drive d) (ρ : MState d) : drive (star U) (drive U ρ) = ρ := by
  apply MState.M_Injective
  rw [drive_matrix, drive_matrix, HermitianMat.conj_conj]
  change ρ.M.conj (star U.val * U.val) = _
  rw [U.2.1, HermitianMat.conj_one]

theorem entropy_drive (U : Drive d) (ρ : MState d) : Sᵥₙ (drive U ρ) = Sᵥₙ ρ := by
  rw [Sᵥₙ_eq_neg_trace_log, drive_matrix, HermitianMat.log_conj_unitary,
    HermitianMat.inner_conj_unitary, Sᵥₙ_eq_neg_trace_log]

theorem drive_expectation (U : Drive d) (ρ : MState d) (A : HermitianMat d ℂ) :
    (drive U ρ).exp_val A = ρ.exp_val (A.conj (star U).val) := by
  rw [MState.exp_val, drive_matrix, MState.exp_val,
    ← HermitianMat.inner_conj_unitary ρ.M _ U, HermitianMat.conj_conj]
  change _ = ⟪ρ.M.conj U.val, A.conj (U.val * star U.val)⟫
  rw [U.2.2, HermitianMat.conj_one]

theorem conj_fixed_iff (U : Drive d) (A : HermitianMat d ℂ) :
    A.conj U.val = A ↔ Commute U.val A.mat := by
  rw [HermitianMat.ext_iff, HermitianMat.conj_apply_mat, ← Matrix.star_eq_conjTranspose]
  constructor
  · intro h
    have he := congrArg (fun A : Matrix d d ℂ => A * U.val) h
    change U.val * A.mat * star U.val * U.val = A.mat * U.val at he
    rwa [Matrix.mul_assoc, U.2.1, Matrix.mul_one] at he
  · intro h
    rw [h.eq, Matrix.mul_assoc, U.2.2, Matrix.mul_one]

theorem drive_fixed_iff (U : Drive d) (ρ : MState d) :
    drive U ρ = ρ ↔ Commute U.val ρ.M.mat := by
  rw [← MState.M_Injective.eq_iff, drive_matrix, conj_fixed_iff]

theorem partition_conj (U : Drive d) (H : HermitianMat d ℂ) (β : ℝ) :
    partition (H.conj U.val) β = partition H β := by
  rw [partition, weight_cfc, HermitianMat.cfc_conj_unitary,
    HermitianMat.trace_conj_unitary, partition, weight_cfc]

variable [Nonempty d]

theorem drive_gibbs (U : Drive d) (H : HermitianMat d ℂ) (β : ℝ) :
    drive U (gibbs H β) = gibbs (H.conj U.val) β := by
  apply MState.M_Injective
  rw [drive_matrix, gibbs_cfc, gibbs_cfc, partition_conj, HermitianMat.cfc_conj_unitary]

def meanWork (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) : ℝ :=
  (drive U (gibbs H β)).exp_val K - internalEnergy H β

def freeEnergyChange (H K : HermitianMat d ℂ) (β : ℝ) : ℝ :=
  freeEnergy K β (gibbs K β) - freeEnergy H β (gibbs H β)

theorem work_excess (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) :
    meanWork H K U β - freeEnergyChange H K β =
      freeEnergy K β (drive U (gibbs H β)) - freeEnergy K β (gibbs K β) := by
  unfold meanWork freeEnergyChange freeEnergy internalEnergy
  rw [entropy_drive]
  ring

theorem dissipated_work (H K : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : β ≠ 0) :
    (qRelativeEnt (drive U (gibbs H β)) (gibbs K β)).toEReal =
      ((β * (meanWork H K U β - freeEnergyChange H K β) : ℝ) : EReal) := by
  rw [work_excess, relative_freeEnergy K hb]

theorem work_bound (H K : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : 0 < β) :
    freeEnergyChange H K β ≤ meanWork H K U β := by
  rw [← sub_nonneg, work_excess, sub_nonneg]
  exact freeEnergy_minimum K hb _

theorem work_saturates_iff (H K : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : β ≠ 0) :
    meanWork H K U β = freeEnergyChange H K β ↔ drive U (gibbs H β) = gibbs K β := by
  rw [← sub_eq_zero, work_excess, sub_eq_zero, freeEnergy_eq_iff K hb]

theorem passive (H : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : 0 < β) :
    0 ≤ meanWork H H U β := by
  simpa only [freeEnergyChange, sub_self] using work_bound H H U hb

theorem passive_eq_iff (H : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : β ≠ 0) :
    meanWork H H U β = 0 ↔ Commute U.val H.mat := by
  have he : freeEnergyChange H H β = 0 := sub_self _
  rw [← he, work_saturates_iff _ _ _ hb, drive_gibbs, ← conj_fixed_iff]
  constructor
  · intro hc
    have hl := congrArg (fun ρ : MState d => ρ.M.log) hc
    change (gibbs (H.conj U.val) β).M.log = (gibbs H β).M.log at hl
    rw [log_gibbs, log_gibbs, partition_conj, add_right_inj] at hl
    exact (smul_right_inj (neg_ne_zero.mpr hb)).mp hl
  · intro hc
    rw [hc]

end QM.Thermal
end
