module

public import QuantumInfo.Entropy.VonNeumann

/-!
# Energy eigenprojections and trace identities

Each index names one vector in an orthonormal eigenbasis. A degenerate
eigenvalue therefore has one index for every vector in its eigenspace.
The two-matrix identity below allows different bases, as required for
the variational principle when a trial state does not commute with H.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev level (H : HermitianMat d ℂ) : d → ℝ := H.H.eigenvalues

omit [Fintype d] in
theorem single_pos (i : d) : (Matrix.single i i (1 : ℂ)).PosSemidef := by
  rw [← Matrix.diagonal_single]
  apply Matrix.PosSemidef.diagonal
  intro j
  by_cases hij : j = i <;> simp [hij]

/-- The rank-one projection onto one vector of the chosen energy basis. -/
def eigenProjector (H : HermitianMat d ℂ) (i : d) : HermitianMat d ℂ :=
  ⟨_, ((single_pos i).mul_mul_conjTranspose_same H.H.eigenvectorUnitary.val).isHermitian⟩

theorem eigenProjector_mat (H : HermitianMat d ℂ) (i : d) :
    (eigenProjector H i).mat = H.H.eigenvectorUnitary.val * Matrix.single i i 1 *
      H.H.eigenvectorUnitary.valᴴ := rfl

theorem eigenProjector_nonneg (H : HermitianMat d ℂ) (i : d) :
    0 ≤ eigenProjector H i :=
  HermitianMat.zero_le_iff.mpr
    ((single_pos i).mul_mul_conjTranspose_same H.H.eigenvectorUnitary.val)

theorem eigenProjector_trace (H : HermitianMat d ℂ) (i : d) :
    (eigenProjector H i).trace = 1 := by
  rw [HermitianMat.trace_eq_re_trace, eigenProjector_mat,
    Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, H.H.eigenvectorUnitary.2.1, one_mul]
  simp

theorem eigenProjector_mul (H : HermitianMat d ℂ) (i j : d) :
    (eigenProjector H i).mat * (eigenProjector H j).mat =
      if i = j then (eigenProjector H i).mat else 0 := by
  let U := H.H.eigenvectorUnitary.val
  have hU : Uᴴ * U = 1 := H.H.eigenvectorUnitary.2.1
  change U * Matrix.single i i 1 * Uᴴ * (U * Matrix.single j j 1 * Uᴴ) =
    if i = j then U * Matrix.single i i 1 * Uᴴ else 0
  rw [Matrix.mul_assoc (U * _) _, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hU,
    one_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc (Matrix.single i i 1)]
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_assoc U]
  · simp [h]

theorem eigenProjector_inner (H : HermitianMat d ℂ) (i j : d) :
    ⟪eigenProjector H i, eigenProjector H j⟫ = if i = j then 1 else 0 := by
  rw [HermitianMat.inner_eq_re_trace, eigenProjector_mul]
  split
  · rw [← HermitianMat.trace_eq_re_trace, eigenProjector_trace]
  · simp

theorem cfc_expansion (H : HermitianMat d ℂ) (f : ℝ → ℝ) :
    H.cfc f = ∑ i, f (level H i) • eigenProjector H i := by
  apply HermitianMat.ext
  rw [HermitianMat.cfc_toMat_eq_sum_smul_proj, HermitianMat.mat_finset_sum]
  rfl

theorem eigenProjector_sum (H : HermitianMat d ℂ) : ∑ i, eigenProjector H i = 1 := by
  simpa using (cfc_expansion H (fun _ => 1)).symm

theorem energy_expansion (H : HermitianMat d ℂ) : H = ∑ i, level H i • eigenProjector H i := by
  simpa using cfc_expansion H id

theorem cfc_inner_eigenProjector (H : HermitianMat d ℂ) (f : ℝ → ℝ) (j : d) :
    ⟪H.cfc f, eigenProjector H j⟫ = f (level H j) := by
  rw [cfc_expansion, sum_inner]
  simp [eigenProjector_inner]

theorem inner_cfc_same (H : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    ⟪H.cfc f, H.cfc g⟫ = (H.cfc (fun x => f x * g x)).trace := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.trace_eq_re_trace,
    HermitianMat.mat_cfc_mul_apply]

/-- The overlap of two rank-one eigenprojections is a transition probability. -/
def overlap (A B : HermitianMat d ℂ) (i j : d) : ℝ :=
  ⟪eigenProjector A i, eigenProjector B j⟫

theorem overlap_nonneg (A B : HermitianMat d ℂ) (i j : d) : 0 ≤ overlap A B i j :=
  HermitianMat.inner_ge_zero (eigenProjector_nonneg A i) (eigenProjector_nonneg B j)

theorem overlap_row (A B : HermitianMat d ℂ) (i : d) : ∑ j, overlap A B i j = 1 := by
  unfold overlap
  rw [← inner_sum, eigenProjector_sum, HermitianMat.inner_one, eigenProjector_trace]

theorem overlap_column (A B : HermitianMat d ℂ) (j : d) : ∑ i, overlap A B i j = 1 := by
  unfold overlap
  rw [← sum_inner, eigenProjector_sum, HermitianMat.one_inner, eigenProjector_trace]

theorem inner_cfc_pair (A B : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    ⟪A.cfc f, B.cfc g⟫ =
      ∑ i, ∑ j, f (level A i) * g (level B j) * overlap A B i j := by
  rw [cfc_expansion, cfc_expansion, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm,
    overlap]

end QM.Thermal
end
