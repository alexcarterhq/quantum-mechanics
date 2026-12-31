module

public import QM.Thermal.Gibbs
import Mathlib.Tactic.Ring

/-!
# Ground energy and degeneracy

The ground projector includes all eigenvectors at the minimum energy,
so its normalization does not depend on a choice of vector within a
degenerate level.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

def groundIndex (H : HermitianMat d ℂ) : d :=
  Classical.choose (Finset.exists_min_image Finset.univ (level H) Finset.univ_nonempty)

def groundEnergy (H : HermitianMat d ℂ) : ℝ := level H (groundIndex H)

theorem ground_le (H : HermitianMat d ℂ) (i : d) : groundEnergy H ≤ level H i :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ (level H)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def groundIndices (H : HermitianMat d ℂ) : Finset d :=
  Finset.univ.filter (fun i => level H i = groundEnergy H)

def degeneracy (H : HermitianMat d ℂ) : ℕ := (groundIndices H).card

theorem degeneracy_pos (H : HermitianMat d ℂ) : 0 < (degeneracy H : ℝ) := by
  have hc : 0 < degeneracy H := Finset.card_pos.mpr
    ⟨groundIndex H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact Nat.cast_pos.mpr hc

def groundProjector (H : HermitianMat d ℂ) : HermitianMat d ℂ :=
  H.cfc fun E => if E = groundEnergy H then 1 else 0

theorem groundProjector_trace (H : HermitianMat d ℂ) :
    (groundProjector H).trace = (degeneracy H : ℝ) := by
  rw [groundProjector, HermitianMat.trace_cfc_eq, Finset.sum_boole]
  rfl

theorem groundProjector_nonneg (H : HermitianMat d ℂ) : 0 ≤ groundProjector H := by
  rw [groundProjector, HermitianMat.cfc_nonneg_iff]
  intro i
  split <;> simp

theorem groundProjector_square (H : HermitianMat d ℂ) :
    (groundProjector H).mat * (groundProjector H).mat = (groundProjector H).mat := by
  unfold groundProjector
  rw [← HermitianMat.mat_cfc_mul_apply]
  congr 2
  funext E
  split <;> simp

theorem groundProjector_energy (H : HermitianMat d ℂ) :
    H.mat * (groundProjector H).mat = groundEnergy H • (groundProjector H).mat := by
  unfold groundProjector
  conv_lhs => lhs; rw [← H.cfc_id]
  rw [← HermitianMat.mat_cfc_mul_apply, ← HermitianMat.mat_smul, ← HermitianMat.cfc_const_mul]
  congr 2
  funext E
  split
  · rename_i he
    rw [he, id_eq]
  · simp

/-- The canonical zero-temperature candidate, mixed uniformly within a degenerate ground level. -/
def groundState (H : HermitianMat d ℂ) : MState d where
  M := (degeneracy H : ℝ)⁻¹ • groundProjector H
  nonneg := smul_nonneg (inv_nonneg.mpr (degeneracy_pos H).le) (groundProjector_nonneg H)
  tr := by rw [HermitianMat.trace_smul, groundProjector_trace, inv_mul_cancel₀ (degeneracy_pos H).ne']

theorem groundState_cfc (H : HermitianMat d ℂ) :
    (groundState H).M =
      H.cfc (fun E => if E = groundEnergy H then (degeneracy H : ℝ)⁻¹ else 0) := by
  change (degeneracy H : ℝ)⁻¹ • H.cfc _ = _
  rw [← HermitianMat.cfc_const_mul]
  congr 1
  funext E
  split <;> simp

theorem groundState_expansion (H : HermitianMat d ℂ) :
    (groundState H).M =
      ∑ i, (if level H i = groundEnergy H then (degeneracy H : ℝ)⁻¹ else 0) •
        eigenProjector H i := by
  rw [groundState_cfc, cfc_expansion]

theorem groundState_energy (H : HermitianMat d ℂ) :
    (groundState H).exp_val H = groundEnergy H := by
  have he : H.mat * (groundState H).M.mat = groundEnergy H • (groundState H).M.mat := by
    change H.mat * ((degeneracy H : ℝ)⁻¹ • groundProjector H).mat = _
    rw [HermitianMat.mat_smul, Matrix.mul_smul, groundProjector_energy, smul_comm]
    rfl
  rw [MState.exp_val, real_inner_comm, HermitianMat.inner_eq_re_trace, he,
    ← HermitianMat.mat_smul, ← HermitianMat.trace_eq_re_trace, HermitianMat.trace_smul,
    MState.tr, mul_one]

theorem residual_entropy (H : HermitianMat d ℂ) :
    Sᵥₙ (groundState H) = Real.log (degeneracy H) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, groundState_cfc,
    ← HermitianMat.cfc_comp_apply, HermitianMat.trace_cfc_eq]
  have h (i : d) : Real.negMulLog
      (if level H i = groundEnergy H then (degeneracy H : ℝ)⁻¹ else 0) =
      if level H i = groundEnergy H then (degeneracy H : ℝ)⁻¹ * Real.log (degeneracy H)
      else 0 := by
    split
    · rw [Real.negMulLog, Real.log_inv]
      ring
    · exact Real.negMulLog_zero
  change ∑ i, Real.negMulLog (if level H i = groundEnergy H then
    (degeneracy H : ℝ)⁻¹ else 0) = _
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (degeneracy H : ℝ) * ((degeneracy H : ℝ)⁻¹ * Real.log (degeneracy H)) = _
  rw [← mul_assoc, mul_inv_cancel₀ (degeneracy_pos H).ne', one_mul]

end QM.Thermal
end
