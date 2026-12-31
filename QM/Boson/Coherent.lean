module

public import QM.Boson.Product
public import QM.Boson.Action
import Mathlib.Tactic.Positivity

/-!
# Multimode coherent vectors in the occupation Hilbert space

A coherent vector is the normalized product of the single-mode number
amplitudes. Its joint law factors into Poisson weights. The exact moment
bounds put it in D(N), and it is a joint annihilation eigenvector.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coherent (α : ι → ℂ) : Space ι := productState (fun i => Coherent.state (α i))

theorem coherent_apply (α : ι → ℂ) (n : Occupation ι) :
    coherent α n = ∏ i, Coherent.amplitude (α i) (n i) := rfl

theorem coherent_poisson (α : ι → ℂ) (n : Occupation ι) :
    ‖coherent α n‖ ^ 2 = ∏ i, Coherent.poisson (α i) (n i) := by
  rw [coherent_apply, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun _ _ => Coherent.amplitude_sq _ _)

@[simp] theorem norm_coherent (α : ι → ℂ) : ‖coherent α‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  apply (norm_sq_hasSum _).unique
  simp only [coherent_poisson]
  exact product_normalized (p := fun i => Coherent.poisson (α i))
    (fun i => Coherent.poisson_nonneg _) (fun i => Coherent.poisson_hasSum _)

theorem coherent_zero : coherent (0 : ι → ℂ) = vacuum ι := by
  apply lp.ext
  funext n
  rw [coherent, productState_apply]
  simp only [Pi.zero_apply, Coherent.state_zero_label, lp.single_apply, Pi.single_apply,
    vacuum, ket_apply]
  by_cases hn : n = 0
  · subst n
    simp
  rw [ite_eq_right (Ne.symm hn)]
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := Function.ne_iff.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem coherent_mean (α : ι → ℂ) (i : ι) :
    HasSum (fun n => (n i : ℝ) * ‖coherent α n‖ ^ 2) (Coherent.intensity (α i)) := by
  simp only [coherent_poisson]
  exact product_moment (p := fun i => Coherent.poisson (α i))
    (fun i => Coherent.poisson_nonneg _) (fun i => Coherent.poisson_hasSum _) i
    (f := fun k => k) (fun k => Nat.cast_nonneg _) (Coherent.poisson_mean _)

theorem coherent_variance (α : ι → ℂ) (i : ι) :
    HasSum (fun n => ((n i : ℝ) - Coherent.intensity (α i)) ^ 2 * ‖coherent α n‖ ^ 2)
      (Coherent.intensity (α i)) := by
  simp only [coherent_poisson]
  exact product_moment (p := fun i => Coherent.poisson (α i))
    (fun i => Coherent.poisson_nonneg _) (fun i => Coherent.poisson_hasSum _) i
    (f := fun k => ((k : ℝ) - Coherent.intensity (α i)) ^ 2) (fun k => sq_nonneg _)
    (Coherent.poisson_variance _)

theorem coherent_second (α : ι → ℂ) (i : ι) :
    HasSum (fun n => (n i : ℝ) ^ 2 * ‖coherent α n‖ ^ 2)
      (Coherent.intensity (α i) ^ 2 + Coherent.intensity (α i)) := by
  simp only [coherent_poisson]
  exact product_moment (p := fun i => Coherent.poisson (α i))
    (fun i => Coherent.poisson_nonneg _) (fun i => Coherent.poisson_hasSum _) i
    (f := fun k => (k : ℝ) ^ 2) (fun k => sq_nonneg _) (Coherent.poisson_second _)

theorem coherent_mem_number (α : ι → ℂ) : coherent α ∈ (number ι).domain :=
  (number_domain_iff_modes _).mpr (fun i => (modeNumber_domain _ _).mpr
    (coherent_second α i).summable)

theorem coherent_total_mean (α : ι → ℂ) :
    (⟪coherent α, number ι ⟨_, coherent_mem_number α⟩⟫_ℂ).re =
      ∑ i, Coherent.intensity (α i) := by
  apply (number_mean ⟨_, coherent_mem_number α⟩).unique
  simp only [grade, Nat.cast_sum, Finset.sum_mul]
  exact hasSum_sum (f := fun i n => (n i : ℝ) * ‖coherent α n‖ ^ 2)
    (fun i _ => coherent_mean α i)

theorem coherent_overlap (α β : ι → ℂ) :
    ⟪coherent α, coherent β⟫_ℂ = ∏ i, ⟪Coherent.state (α i), Coherent.state (β i)⟫_ℂ :=
  productState_inner _ _

theorem coherent_overlap_sq (α β : ι → ℂ) :
    ‖⟪coherent α, coherent β⟫_ℂ‖ ^ 2 = Real.exp (-(∑ i, ‖α i - β i‖ ^ 2)) := by
  rw [coherent_overlap, norm_prod, ← Finset.prod_pow, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl (fun _ _ => Coherent.overlap_sq _ _)

theorem coherent_step (α : ι → ℂ) (i : ι) (n : Occupation ι) :
    root (n i + 1) * coherent α (up i n) = α i * coherent α n := by
  rw [coherent_apply, coherent_apply,
    ← Finset.mul_prod_erase Finset.univ (fun j => Coherent.amplitude (α j) (up i n j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => Coherent.amplitude (α j) (n j))
      (Finset.mem_univ i), up_self, ← mul_assoc, root_succ, Coherent.amplitude_step,
    ← mul_assoc]
  apply congrArg (α i * Coherent.amplitude (α i) (n i) * ·)
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [up_other (Ne.symm (Finset.mem_erase.mp hj).1)]

theorem coherent_mem_annihilation (α : ι → ℂ) (i : ι) :
    coherent α ∈ (annihilation i).domain :=
  (annihilation_domain_iff i _).mpr (coherent_mean α i).summable

theorem coherent_eigenvector (α : ι → ℂ) (i : ι) :
    annihilation i ⟨_, coherent_mem_annihilation α i⟩ = α i • coherent α := by
  apply lp.ext
  funext n
  rw [annihilation_apply]
  exact coherent_step α i n

/-- Expectation of any lifted one-body matrix on the normalized coherent state. -/
theorem coherent_dGamma (A : Matrix ι ι ℂ) (α : ι → ℂ) :
    ⟪coherent α, dGamma A ⟨_, number_domain_le_dGamma A (coherent_mem_number α)⟩⟫_ℂ =
      ∑ i, ∑ j, A i j * (conj (α i) * α j) := by
  let x : (number ι).domain := ⟨_, coherent_mem_number α⟩
  have he (i j : ι) :
      ⟪coherent α, transferOnNumber i j x⟫_ℂ = conj (α i) * α j := by
    have hw := LinearPMap.mem_domain_of_mem_compRestricted_domain
      (Submodule.inclusion (transfer_domain i j) x)
    have hp := (adjoint_pairing i ⟨_, coherent_mem_annihilation α i⟩ ⟨_, hw⟩).symm
    refine hp.trans ?_
    change ⟪annihilation i ⟨_, coherent_mem_annihilation α i⟩,
      annihilation j ⟨_, coherent_mem_annihilation α j⟩⟫_ℂ = _
    rw [coherent_eigenvector, coherent_eigenvector, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_coherent]
    simp
  change ⟪coherent α, dGamma A (Submodule.inclusion (number_domain_le_dGamma A) x)⟫_ℂ = _
  simp only [dGamma_action, inner_sum, inner_smul_right, he]

end QM.Boson
end
