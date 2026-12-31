module

public import QM.Boson.CCR
public import QM.Wave.EnergyBasis

/-!
# Diagonal observables in the occupation basis

The occupation representation itself is a complete spectral basis.
The operator from a real diagonal is identified with the maximal
adjoint obtained by testing on number states.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*}

/-- A real assignment on the configurations gives a complete energy basis. -/
def energyBasis (f : Occupation ι → ℝ) : Wave.EnergyBasis (Occupation ι) (Space ι) where
  modes := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  level := f

def diagonal (f : Occupation ι → ℝ) : Operator ι := (energyBasis f).hamiltonian.op

variable (f : Occupation ι → ℝ)

theorem diagonal_selfAdjoint : IsSelfAdjoint (diagonal f) :=
  (energyBasis f).hamiltonian.isSelfAdjoint_op

theorem diagonal_domain (x : Space ι) :
    x ∈ (diagonal f).domain ↔ Summable (fun n => (f n) ^ 2 * ‖x n‖ ^ 2) := by
  have h : x ∈ (diagonal f).domain ↔
      Summable (fun n => ‖(f n : ℂ) * x n‖ ^ 2) := (energyBasis f).mem_domain_iff x
  simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem diagonal_apply (x : (diagonal f).domain) (n : Occupation ι) :
    diagonal f x n = (f n : ℂ) * x.val n := (energyBasis f).coefficient x n

theorem diagonal_mean (x : (diagonal f).domain) :
    HasSum (fun n => ((f n * ‖x.val n‖ ^ 2 : ℝ) : ℂ)) ⟪x.val, diagonal f x⟫_ℂ :=
  (energyBasis f).mean_energy x

theorem diagonal_eigenvalue (z : ℂ) :
    (∃ x : (diagonal f).domain, x.val ≠ 0 ∧ diagonal f x = z • x.val) ↔
      ∃ n, (f n : ℂ) = z := (energyBasis f).eigenvalue_iff z

variable [Fintype ι]

@[simp] theorem energyBasis_modes (n : Occupation ι) : (energyBasis f).modes n = ket n :=
  (energyBasis f).modes.repr_self n

theorem diagonal_ket_mem (n : Occupation ι) : ket n ∈ (diagonal f).domain :=
  energyBasis_modes f n ▸ (energyBasis f).mode_mem_domain n

theorem diagonal_ket (n : Occupation ι) :
    diagonal f ⟨ket n, diagonal_ket_mem f n⟩ = (f n : ℂ) • ket n := by
  have he : (⟨ket n, diagonal_ket_mem f n⟩ : (diagonal f).domain) =
      ⟨(energyBasis f).modes n, (energyBasis f).mode_mem_domain n⟩ :=
    Subtype.ext (energyBasis_modes f n).symm
  rw [he]
  exact ((energyBasis f).hamiltonian_mode n).trans
    (congrArg ((f n : ℂ) • ·) (energyBasis_modes f n))

def diagonalCore : CoreOp ι := onBasis fun n => (f n : ℂ) • e n

@[simp] theorem diagonalCore_e (n : Occupation ι) :
    diagonalCore f (e n) = (f n : ℂ) • e n := onBasis_e _ _

theorem diagonalCore_row (x : Space ι) (n : Occupation ι) :
    row (diagonalCore f) x n = (f n : ℂ) * x n := by
  rw [row, diagonalCore_e, Submodule.coe_smul, coe_e, inner_smul_left,
    Complex.conj_ofReal, inner_ket_left]

/-- Identification of the diagonal operator with a maximal occupation matrix. -/
theorem diagonal_eq_maximal : diagonal f = maximalAdjoint (diagonalCore f) := by
  apply LinearPMap.ext
  · ext x
    rw [diagonal_domain, maximal_domain_iff, mem_two_iff]
    simp only [diagonalCore_row, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  intro x hx hy
  apply lp.ext
  funext n
  rw [diagonal_apply, maximal_apply, diagonalCore_row]

theorem diagonalCore_pair : CorePair (diagonalCore f) (diagonalCore f) := by
  apply corePair_of_basis
  intro n m
  change ⟪(diagonalCore f (e n) : Space ι), (e m : Space ι)⟫_ℂ =
    ⟪(e n : Space ι), (diagonalCore f (e m) : Space ι)⟫_ℂ
  rw [diagonalCore_e, diagonalCore_e, Submodule.coe_smul, Submodule.coe_smul, coe_e, coe_e,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_ket_left, ket_apply]
  split
  · subst m
    rfl
  rw [mul_zero, mul_zero]

theorem diagonalCore_grade : Homogeneous (diagonalCore f) 0 0 := by
  intro n m h
  by_cases he : n = m
  · rw [he]
  simp [he] at h

theorem diagonal_closure : (onCore (diagonalCore f)).closure = diagonal f := by
  rw [diagonal_eq_maximal]
  exact (diagonalCore_pair f).closure_eq (diagonalCore_grade f)

end QM.Boson
end
