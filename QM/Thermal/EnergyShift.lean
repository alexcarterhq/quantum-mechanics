module

public import QM.Thermal.Protocol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Detailed balance for operators of definite energy shift

If [H,C] = E C, only matrix elements between energy levels separated by
E can be nonzero. Transport through the thermal density matrix therefore
multiplies C by a scalar Boltzmann factor. Combining this fact with the
anticommutator gives the Fermi–Dirac factor for a normalized ladder.
-/

@[expose] public section
noncomputable section
namespace QM.Thermal

open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

def Raises (H : HermitianMat d ℂ) (C : Matrix d d ℂ) (E : ℝ) : Prop :=
  H.mat * C = C * H.mat + E • C

theorem projector_mul_energy (H : HermitianMat d ℂ) (i : d) :
    (eigenProjector H i).mat * H.mat = level H i • (eigenProjector H i).mat := by
  have he := congrArg (fun A : HermitianMat d ℂ => A.mat) (energy_expansion H)
  change H.mat = (∑ i, level H i • eigenProjector H i).mat at he
  rw [he, HermitianMat.mat_finset_sum, Finset.mul_sum]
  simp only [HermitianMat.mat_smul, Matrix.mul_smul, eigenProjector_mul]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hji
    rw [ite_eq_right hji.symm, smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem energy_mul_projector (H : HermitianMat d ℂ) (i : d) :
    H.mat * (eigenProjector H i).mat = level H i • (eigenProjector H i).mat := by
  have he := congrArg Matrix.conjTranspose (projector_mul_energy H i)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
    HermitianMat.conjTranspose_mat] using he

theorem projector_ext (H : HermitianMat d ℂ) {X Y : Matrix d d ℂ}
    (he : ∀ i j, (eigenProjector H i).mat * X * (eigenProjector H j).mat =
      (eigenProjector H i).mat * Y * (eigenProjector H j).mat) : X = Y := by
  have hs : ∑ i, (eigenProjector H i).mat = 1 := by
    rw [← HermitianMat.mat_finset_sum, eigenProjector_sum, HermitianMat.mat_one]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he i j))
  simpa only [← Finset.mul_sum, hs, Matrix.mul_one, ← Finset.sum_mul, Matrix.one_mul] using h

theorem selection_rule {H : HermitianMat d ℂ} {C : Matrix d d ℂ} {E : ℝ}
    (hc : Raises H C E) (i j : d) (hne : level H i ≠ level H j + E) :
    (eigenProjector H i).mat * C * (eigenProjector H j).mat = 0 := by
  let P := (eigenProjector H i).mat
  let Q := (eigenProjector H j).mat
  have he : P * (H.mat * C) * Q = P * (C * H.mat + E • C) * Q := by rw [hc]
  have hi : P * H.mat = level H i • P := projector_mul_energy H i
  have hj : H.mat * Q = level H j • Q := energy_mul_projector H j
  rw [← Matrix.mul_assoc P H.mat, hi, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, ← Matrix.mul_assoc P C H.mat, Matrix.mul_assoc (P * C) H.mat,
    hj, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← add_smul] at he
  apply (smul_right_inj (sub_ne_zero.mpr hne)).mp
  rw [sub_smul, smul_zero]
  exact sub_eq_zero.mpr he

def fermiDirac (β E : ℝ) : ℝ := 1 / (1 + Real.exp (β * E))

theorem fermiDirac_fraction (β E : ℝ) :
    fermiDirac β E = Real.exp (-β * E) / (1 + Real.exp (-β * E)) := by
  rw [fermiDirac, neg_mul, Real.exp_neg]
  have h := Real.exp_pos (β * E)
  field_simp
  ring

theorem fermiDirac_pos (β E : ℝ) : 0 < fermiDirac β E :=
  div_pos zero_lt_one (add_pos zero_lt_one (Real.exp_pos _))

theorem fermiDirac_lt_one (β E : ℝ) : fermiDirac β E < 1 := by
  rw [fermiDirac]
  exact (div_lt_one (add_pos zero_lt_one (Real.exp_pos _))).mpr (lt_add_of_pos_right _ (Real.exp_pos _))

variable [Nonempty d]

theorem project_gibbs (H : HermitianMat d ℂ) (β : ℝ) (i : d) :
    (gibbs H β).M.mat * (eigenProjector H i).mat =
      boltzmann H β i • (eigenProjector H i).mat := by
  have he := congrArg Matrix.conjTranspose (gibbs_project H β i)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
    HermitianMat.conjTranspose_mat] using he

theorem gibbs_shift {H : HermitianMat d ℂ} {C : Matrix d d ℂ} {E : ℝ}
    (hc : Raises H C E) (β : ℝ) :
    (gibbs H β).M.mat * C = Real.exp (-β * E) • (C * (gibbs H β).M.mat) := by
  apply projector_ext H
  intro i j
  rw [← Matrix.mul_assoc _ (gibbs H β).M.mat, gibbs_project, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ C,
    Matrix.mul_assoc (_ * C) (gibbs H β).M.mat, project_gibbs, Matrix.mul_smul, smul_smul]
  by_cases h : level H i = level H j + E
  · have hp : boltzmann H β i = Real.exp (-β * E) * boltzmann H β j := by
      rw [boltzmann, boltzmann, h, mul_add, Real.exp_add]
      ring
    rw [hp]
  · rw [selection_rule hc i j h, smul_zero, smul_zero]

theorem trace_balance {H : HermitianMat d ℂ} {C : Matrix d d ℂ} {E : ℝ}
    (hc : Raises H C E) (β : ℝ) (B : Matrix d d ℂ) :
    ((gibbs H β).M.mat * (C * B)).trace =
      (Real.exp (-β * E) : ℂ) * ((gibbs H β).M.mat * (B * C)).trace := by
  rw [← Matrix.mul_assoc, gibbs_shift hc, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.mul_assoc, Matrix.trace_mul_comm C, Matrix.mul_assoc]
  exact RCLike.real_smul_eq_coe_mul _ _

/-- A correlation identity. The coefficient c allows distinct creation
and annihilation orbitals with nonzero overlap. -/
theorem fermionic_balance {H : HermitianMat d ℂ} {C B : Matrix d d ℂ} {E : ℝ} {c : ℂ}
    (hc : Raises H C E) (hcar : C * B + B * C = c • (1 : Matrix d d ℂ)) (β : ℝ) :
    ((gibbs H β).M.mat * (C * B)).trace = (fermiDirac β E : ℂ) * c := by
  have ht : ((gibbs H β).M.mat * (C * B)).trace +
      ((gibbs H β).M.mat * (B * C)).trace = c := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, hcar, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
    exact congrArg (c * ·) (gibbs H β).tr' |>.trans (mul_one c)
  have hx := trace_balance hc β B
  have hz : (1 : ℂ) + (Real.exp (-β * E) : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos zero_lt_one (Real.exp_pos (-β * E))).ne'
  rw [fermiDirac_fraction, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    ← ht, hx]
  field_simp
  ring

end QM.Thermal
end
