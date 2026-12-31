module

public import QM.Thermal.Protocol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Work fluctuation relations

The reverse experiment starts in equilibrium for the final Hamiltonian
and applies the adjoint drive. All relations below concern the two energy
measurements of the finite isolated system. Work is done on the system.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The probability mass at a given work value, summed over all paths. -/
def workMass (H K : HermitianMat d ℂ) (U : Drive d) (β w : ℝ) : ℝ :=
  ∑ i, ∑ j, if work H K i j = w then joint H K U β i j else 0

variable [Nonempty d]

theorem exponential_change (H K : HermitianMat d ℂ) {β : ℝ} (hb : β ≠ 0) :
    Real.exp (-β * freeEnergyChange H K β) = partition K β / partition H β := by
  rw [freeEnergyChange, freeEnergy_gibbs K hb, freeEnergy_gibbs H hb]
  have he : -β * (-Real.log (partition K β) / β - -Real.log (partition H β) / β) =
      Real.log (partition K β) - Real.log (partition H β) := by
    field_simp
    ring
  rw [he, Real.exp_sub, Real.exp_log (partition_pos K β), Real.exp_log (partition_pos H β)]

theorem exponential_work_path (H K : HermitianMat d ℂ) (U : Drive d)
    (β : ℝ) (i j : d) :
    joint H K U β i j * Real.exp (-β * work H K i j) =
      partition K β / partition H β * joint K H (star U) β j i := by
  have he : Real.exp (-β * level H i) * Real.exp (-β * work H K i j) =
      Real.exp (-β * level K j) := by
    rw [← Real.exp_add, work]
    congr 1
    ring
  rw [joint, joint, transition_reverse H K U, boltzmann, boltzmann, ← he]
  have hz := (partition_pos K β).ne'
  have hy := (partition_pos H β).ne'
  field_simp

/-- Exponential work average for all real inverse temperatures, including zero. -/
theorem jarzynski_ratio (H K : HermitianMat d ℂ) (U : Drive d) (β : ℝ) :
    ∑ i, ∑ j, joint H K U β i j * Real.exp (-β * work H K i j) =
      partition K β / partition H β := by
  simp only [exponential_work_path, ← Finset.mul_sum]
  rw [Finset.sum_comm, joint_normalized, mul_one]

theorem jarzynski (H K : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : β ≠ 0) :
    ∑ i, ∑ j, joint H K U β i j * Real.exp (-β * work H K i j) =
      Real.exp (-β * freeEnergyChange H K β) := by
  rw [jarzynski_ratio, exponential_change H K hb]

theorem jarzynski_cycle (H : HermitianMat d ℂ) (U : Drive d) (β : ℝ) :
    ∑ i, ∑ j, joint H H U β i j * Real.exp (-β * work H H i j) = 1 := by
  rw [jarzynski_ratio, div_self (partition_pos H β).ne']

/-- Multiplicative form, valid even if the path has zero probability. -/
theorem crooks_path (H K : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : β ≠ 0) (i j : d) :
    joint H K U β i j =
      Real.exp (β * (work H K i j - freeEnergyChange H K β)) *
        joint K H (star U) β j i := by
  apply mul_right_cancel₀ (Real.exp_pos (-β * work H K i j)).ne'
  rw [exponential_work_path, ← exponential_change H K hb, mul_right_comm _ (joint _ _ _ _ _ _),
    ← Real.exp_add]
  congr 2
  ring

/-- Grouping paths by their work gives the Crooks relation with reversed work. -/
theorem crooks (H K : HermitianMat d ℂ) (U : Drive d) {β : ℝ} (hb : β ≠ 0) (w : ℝ) :
    workMass H K U β w =
      Real.exp (β * (w - freeEnergyChange H K β)) * workMass K H (star U) β (-w) := by
  unfold workMass
  rw [Finset.sum_comm (f := fun j i =>
    if work K H j i = -w then joint K H (star U) β j i else 0)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : work K H j i = -work H K i j := (neg_sub _ _).symm
  simp only [he, neg_inj]
  split
  · rename_i hw
    rw [crooks_path H K U hb, hw]
  · rw [mul_zero]

/-- Probability of supplying at least ε less than the equilibrium free-energy change. -/
theorem work_lower_tail (H K : HermitianMat d ℂ) (U : Drive d)
    {β : ℝ} (hb : 0 < β) (ε : ℝ) :
    (∑ i, ∑ j, if work H K i j ≤ freeEnergyChange H K β - ε
      then joint H K U β i j else 0) ≤ Real.exp (-β * ε) := by
  calc
    _ ≤ ∑ j, ∑ i, Real.exp (-β * ε) * joint K H (star U) β j i := by
      rw [Finset.sum_comm (f := fun j i => Real.exp (-β * ε) * joint K H (star U) β j i)]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i hw
        rw [crooks_path H K U hb.ne']
        apply mul_le_mul_of_nonneg_right _ (joint_nonneg _ _ _ _ _ _)
        apply Real.exp_le_exp.mpr
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) hb.le
      · exact mul_nonneg (Real.exp_pos _).le (joint_nonneg _ _ _ _ _ _)
    _ = _ := by simp only [← Finset.mul_sum, joint_normalized, mul_one]

end QM.Thermal
end
