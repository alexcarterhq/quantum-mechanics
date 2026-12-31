module

public import QM.Lindblad.Structure.Recovery

/-!
# A traceless Lindblad representation

The compression selects a CP map whose every Kraus decomposition
uses traceless jumps. The drift construction fixes the scalar
freedom of the energy by imposing trace zero.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Structure

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem trace_choi_left (X : Mat d) : (choi (left X)).trace = X.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, choi_left]

theorem trace_column {C : Mat (d × d)} (h : C.IsHermitian) :
    (column C)ᴴ.trace = (column C).trace := by
  rw [column, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    line_adjoint, h.eq, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm (line d) C, mul_assoc (line d) C]
  simp

theorem trace_energy (hbar : Hbar) {D : Super d} (h : Conditions D) :
    (energy hbar D).trace = 0 := by
  have ht := trace_column h.hermitian
  rw [← driftOf_choi, Matrix.trace_conjTranspose, trace_choi_left] at ht
  rw [energy, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, ht, sub_self,
    smul_zero]

theorem contract_noise [Nonempty d] (D : Super d) :
    contract (choi (noise D)) = 0 := by
  have hm : choi (left (contract (choi (noise D)))) = choi (0 : Super d) := by
    rw [← mul_omega, noise_choi, mul_assoc, complement_mul_omega, mul_zero, map_zero]
  have he := DFunLike.congr_fun (choi_injective hm) (1 : Mat d)
  change contract (choi (noise D)) * 1 = 0 at he
  exact (mul_one _).symm.trans he

variable {ι : Type*} [Fintype ι]

theorem contract_kraus {T : Super d} {K : ι → Mat d}
    (hK : ∀ X, T X = ∑ i, K i * X * (K i)ᴴ) :
    contract (choi T) = ∑ i, star (K i).trace • K i := by
  have he : T.toLinearMap = MatrixMap.of_kraus K K := by
    apply LinearMap.ext
    intro X
    rw [MatrixMap.of_kraus, LinearMap.sum_apply]
    exact hK X
  change contract (MatrixMap.choi_matrix T.toLinearMap) = _
  rw [he, MatrixMap.choi_of_kraus_R]
  ext i j
  simp only [contract, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_kraus [Nonempty d] {D : Super d} {K : ι → Mat d}
    (hK : ∀ X, noise D X = ∑ i, K i * X * (K i)ᴴ) : ∀ i, (K i).trace = 0 := by
  have he := congrArg Matrix.trace (contract_noise D)
  rw [contract_kraus hK, Matrix.trace_sum, Matrix.trace_zero] at he
  simp only [Matrix.trace_smul, smul_eq_mul] at he
  have hn : ∀ i ∈ Finset.univ, 0 ≤ star (K i).trace * (K i).trace :=
    fun _ _ => star_mul_self_nonneg _
  intro i
  exact star_mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp he i
    (Finset.mem_univ _))

def Traceless (M : Model d ι) : Prop := M.H.trace = 0 ∧ ∀ i, (M.jump i).trace = 0

theorem represent_traceless [Nonempty d] (hbar : Hbar) {D : Super d} (h : Conditions D) :
    ∃ M : Model d (d × d), M.hbar = hbar ∧ Traceless M ∧ M.generator = D := by
  obtain ⟨K,hK⟩ := noise_kraus h
  refine ⟨recover hbar D K, rfl, ⟨?_, ?_⟩, recover_generator hbar h hK⟩
  · exact trace_energy hbar h
  exact trace_kraus hK

end Structure

end QM.Lindblad
end
