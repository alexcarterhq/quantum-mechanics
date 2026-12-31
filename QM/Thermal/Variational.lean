module

public import QM.Thermal.Gibbs
public import QM.Thermal.Klein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite quantum Gibbs variational principle

Sᵥₙ is dimensionless and uses natural logarithms. The Massieu functional
Sᵥₙ − βU is meaningful for every real β. The Helmholtz free energy
U − Sᵥₙ/β has energy units and is used only for β ≠ 0.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

def massieu (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) : ℝ :=
  Sᵥₙ ρ - β * ρ.exp_val H

def freeEnergy (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) : ℝ :=
  ρ.exp_val H - Sᵥₙ ρ / β

theorem massieu_freeEnergy (H : HermitianMat d ℂ) {β : ℝ} (hb : β ≠ 0) (ρ : MState d) :
    massieu H β ρ = -β * freeEnergy H β ρ := by
  unfold massieu freeEnergy
  field_simp
  ring

variable [Nonempty d]

theorem log_gibbs_expectation (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) :
    ρ.exp_val (gibbs H β).M.log = -Real.log (partition H β) - β * ρ.exp_val H := by
  rw [log_gibbs, MState.exp_val_add, MState.exp_val_smul, MState.exp_val_one,
    MState.exp_val_smul, mul_one, neg_mul, sub_eq_add_neg]

theorem entropy_gibbs (H : HermitianMat d ℂ) (β : ℝ) :
    Sᵥₙ (gibbs H β) = Real.log (partition H β) + β * internalEnergy H β := by
  rw [Sᵥₙ_eq_neg_trace_log, real_inner_comm]
  change -(gibbs H β).exp_val (gibbs H β).M.log = _
  rw [log_gibbs_expectation, internalEnergy]
  ring

theorem massieu_gibbs (H : HermitianMat d ℂ) (β : ℝ) :
    massieu H β (gibbs H β) = Real.log (partition H β) := by
  rw [massieu, entropy_gibbs, internalEnergy, add_sub_cancel_right]

theorem freeEnergy_gibbs (H : HermitianMat d ℂ) {β : ℝ} (hb : β ≠ 0) :
    freeEnergy H β (gibbs H β) = -Real.log (partition H β) / β := by
  rw [freeEnergy, entropy_gibbs, internalEnergy]
  field_simp
  ring

theorem log_gap (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) :
    ⟪ρ.M, ρ.M.log - (gibbs H β).M.log⟫ = Real.log (partition H β) - massieu H β ρ := by
  rw [inner_sub_right, massieu, Sᵥₙ_eq_neg_trace_log, real_inner_comm ρ.M.log]
  change ⟪ρ.M.log, ρ.M⟫ - ρ.exp_val (gibbs H β).M.log = _
  rw [log_gibbs_expectation]
  ring

theorem relative_gibbs (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) :
    (qRelativeEnt ρ (gibbs H β)).toEReal =
      ((Real.log (partition H β) - massieu H β ρ : ℝ) : EReal) := by
  let hσ := gibbs_nonsingular H β
  rw [qRelativeEnt_rank, log_gap]

/-- The free-energy excess in units k_B T equals the relative entropy. -/
theorem relative_freeEnergy (H : HermitianMat d ℂ) {β : ℝ} (hb : β ≠ 0) (ρ : MState d) :
    (qRelativeEnt ρ (gibbs H β)).toEReal =
      ((β * (freeEnergy H β ρ - freeEnergy H β (gibbs H β)) : ℝ) : EReal) := by
  rw [relative_gibbs, ← massieu_gibbs H β, massieu_freeEnergy H hb,
    massieu_freeEnergy H hb]
  congr 1
  ring

theorem massieu_stability (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) :
    ‖ρ.M - (gibbs H β).M‖ ^ 2 / 2 ≤ Real.log (partition H β) - massieu H β ρ := by
  have h := klein ρ (gibbs H β)
  rwa [relative_gibbs, EReal.coe_le_coe_iff] at h

theorem massieu_maximum (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) :
    massieu H β ρ ≤ Real.log (partition H β) := by
  exact sub_nonneg.mp ((div_nonneg (sq_nonneg _) zero_le_two).trans (massieu_stability H β ρ))

theorem massieu_eq_iff (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d) :
    massieu H β ρ = Real.log (partition H β) ↔ ρ = gibbs H β := by
  constructor
  · intro he
    have h := massieu_stability H β ρ
    rw [he, sub_self] at h
    apply MState.M_Injective
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ρ.M - (gibbs H β).M)]))
  · rintro rfl
    exact massieu_gibbs H β

theorem freeEnergy_stability (H : HermitianMat d ℂ) {β : ℝ} (hb : β ≠ 0) (ρ : MState d) :
    ‖ρ.M - (gibbs H β).M‖ ^ 2 / 2 ≤
      β * (freeEnergy H β ρ - freeEnergy H β (gibbs H β)) := by
  have h := klein ρ (gibbs H β)
  rwa [relative_freeEnergy H hb, EReal.coe_le_coe_iff] at h

theorem freeEnergy_minimum (H : HermitianMat d ℂ) {β : ℝ} (hb : 0 < β) (ρ : MState d) :
    freeEnergy H β (gibbs H β) ≤ freeEnergy H β ρ := by
  have h := (div_nonneg (sq_nonneg _) zero_le_two).trans (freeEnergy_stability H hb.ne' ρ)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hb)

/-- The variational direction reverses at negative inverse temperature. -/
theorem freeEnergy_maximum (H : HermitianMat d ℂ) {β : ℝ} (hb : β < 0) (ρ : MState d) :
    freeEnergy H β ρ ≤ freeEnergy H β (gibbs H β) := by
  have h := (div_nonneg (sq_nonneg _) zero_le_two).trans (freeEnergy_stability H hb.ne ρ)
  exact sub_nonpos.mp (nonpos_of_mul_nonneg_right h hb)

theorem freeEnergy_eq_iff (H : HermitianMat d ℂ) {β : ℝ} (hb : β ≠ 0) (ρ : MState d) :
    freeEnergy H β ρ = freeEnergy H β (gibbs H β) ↔ ρ = gibbs H β := by
  rw [← massieu_eq_iff, ← massieu_gibbs H β, massieu_freeEnergy H hb,
    massieu_freeEnergy H hb, mul_right_inj' (neg_ne_zero.mpr hb)]

theorem unique_minimizer (H : HermitianMat d ℂ) {β : ℝ} (hb : 0 < β) :
    ∃! ρ : MState d, ∀ σ : MState d, freeEnergy H β ρ ≤ freeEnergy H β σ := by
  refine ⟨gibbs H β, freeEnergy_minimum H hb, ?_⟩
  intro ρ h
  exact (freeEnergy_eq_iff H hb.ne' ρ).mp ((h _).antisymm (freeEnergy_minimum H hb ρ))

theorem entropy_maximum (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d)
    (he : ρ.exp_val H = internalEnergy H β) :
    Sᵥₙ ρ ≤ Sᵥₙ (gibbs H β) := by
  have h := massieu_maximum H β ρ
  rw [massieu, he] at h
  rw [entropy_gibbs]
  linarith

theorem entropy_maximum_eq_iff (H : HermitianMat d ℂ) (β : ℝ) (ρ : MState d)
    (he : ρ.exp_val H = internalEnergy H β) :
    Sᵥₙ ρ = Sᵥₙ (gibbs H β) ↔ ρ = gibbs H β := by
  rw [← massieu_eq_iff H β ρ, massieu, he, entropy_gibbs, sub_eq_iff_eq_add]

theorem entropy_dimension_eq_iff (ρ : MState d) :
    Sᵥₙ ρ = Real.log (Fintype.card d) ↔ ρ = MState.uniform := by
  simpa only [massieu, zero_mul, sub_zero, partition_zero, gibbs_zero] using
    massieu_eq_iff (0 : HermitianMat d ℂ) 0 ρ

end QM.Thermal
end
