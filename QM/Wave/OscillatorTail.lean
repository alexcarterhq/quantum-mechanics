module

public import QM.Wave.OscillatorDomain
public import QM.Wave.SpectralVariance
public import QM.Wave.Revival
import Mathlib.Analysis.PSeries

/-!
# A finite mean with infinite variance

For each oscillator we construct a unit state with probabilities proportional
to (n+1)⁻³. It has finite mean energy, and its time evolution revives exactly
as a ray. At no time is the orbit differentiable in the Hilbert norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QM.Wave

/-- On a simple spectrum each resolved energy line has the corresponding
single-mode probability. -/
theorem EnergyBasis.single_weight {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : EnergyBasis ι H)
    (hin : Function.Injective B.level) (ψ : H) (i : ι) :
    (B.resolution.diagonalMeasure ψ).real {B.level i} = B.probability ψ i := by
  classical
  refine (B.event_hasSum (measurableSet_singleton (B.level i)) ψ).unique ?_
  refine (hasSum_ite_eq i (B.probability ψ i)).congr_fun ?_
  intro j
  by_cases he : j = i
  · simp [he]
  · simp [he, hin.ne he]

namespace Oscillator

/-- The positive real Hermite coefficients before normalization. -/
def tailCoeff (n : ℕ) : ℂ := (Real.sqrt (1 / ((n : ℝ) + 1) ^ 3) : ℂ)

theorem tailCoeff_sq (n : ℕ) : ‖tailCoeff n‖ ^ 2 = 1 / ((n : ℝ) + 1) ^ 3 := by
  rw [tailCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

private theorem summable_shift (k : ℕ) (hk : 1 < k) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hk)

def tailSeq : Coherent.Space :=
  ⟨tailCoeff, (Coherent.mem_two_iff _).mpr (by
    simp_rw [tailCoeff_sq]
    exact summable_shift 3 (by decide))⟩

theorem tailSeq_mem : tailSeq ∈ Coherent.domain := by
  rw [Coherent.mem_domain_iff]
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (summable_shift 2 (by decide))
  intro n
  change (n : ℝ) * ‖tailCoeff n‖ ^ 2 ≤ _
  rw [tailCoeff_sq]
  field_simp
  linarith

theorem tailSeq_not_number :
    Coherent.annihilation ⟨tailSeq, tailSeq_mem⟩ ∉ Coherent.domain := by
  intro h
  have hs := (Coherent.number_domain_iff _).mp h
  have h₁ := (Coherent.mem_domain_iff _).mp tailSeq_mem
  have h₂ := (Coherent.norm_sq_hasSum tailSeq).summable
  have h₃ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 1) := by
    refine (hs.add ((h₁.mul_left 2).add h₂)).congr fun n => ?_
    change (n : ℝ) ^ 2 * ‖tailCoeff n‖ ^ 2 +
      (2 * ((n : ℝ) * ‖tailCoeff n‖ ^ 2) + ‖tailCoeff n‖ ^ 2) = _
    rw [tailCoeff_sq]
    field_simp
    ring
  apply Nat.lt_irrefl 1
  apply Real.summable_one_div_nat_pow.mp
  rw [← summable_nat_add_iff 1]
  simpa only [Nat.cast_add, Nat.cast_one] using h₃

variable (Q : Oscillator)

def tailVector : Hilbert := Q.system.modes.repr.symm tailSeq

theorem repr_tailVector : Q.system.modes.repr Q.tailVector = tailSeq :=
  Q.system.modes.repr.apply_symm_apply _

theorem tailVector_not_mem : Q.tailVector ∉ Q.hamiltonian.op.domain := by
  intro h
  have hu := (Q.system.mem_domain_iff _).mp h
  rw [Q.repr_tailVector] at hu
  exact tailSeq_not_number ((Coherent.energy_domain_iff Q.hbar Q.omega
    (mul_pos Q.hbar_pos Q.omega_pos).ne' ⟨tailSeq, tailSeq_mem⟩).mp hu)

theorem tailVector_ne : (‖Q.tailVector‖ : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
  intro he
  apply Q.tailVector_not_mem
  rw [he]
  exact Q.hamiltonian.op.domain.zero_mem

/-- A unit vector with an algebraic tail in its energy measurement. -/
def tail : Hilbert := (‖Q.tailVector‖ : ℂ)⁻¹ • Q.tailVector

theorem norm_tail : ‖Q.tail‖ = 1 := by
  rw [tail, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (Complex.ofReal_ne_zero.mp Q.tailVector_ne)]

theorem tail_probability (n : ℕ) :
    (Q.system.resolution.diagonalMeasure Q.tail).real {Q.energy n} =
      1 / (‖Q.tailVector‖ ^ 2 * ((n : ℝ) + 1) ^ 3) := by
  rw [← Q.system_level, Q.system.single_weight Q.energy_strictMono.injective,
    EnergyBasis.probability, tail, map_smul, Q.repr_tailVector]
  change ‖(‖Q.tailVector‖ : ℂ)⁻¹ * tailCoeff n‖ ^ 2 = _
  rw [norm_mul, mul_pow, tailCoeff_sq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    inv_pow, sq_abs, one_div, one_div, mul_inv]

theorem tail_mem_common : Q.tail ∈ position.domain ∧ Q.tail ∈ Q.momentumOperator.domain := by
  rw [← Q.ladder_domain_iff, tail, map_smul, Q.repr_tailVector]
  exact Coherent.domain.smul_mem _ tailSeq_mem

theorem tail_not_mem : Q.tail ∉ Q.hamiltonian.op.domain := by
  intro h
  have hu := Q.hamiltonian.op.domain.smul_mem (‖Q.tailVector‖ : ℂ) h
  rw [tail, smul_inv_smul₀ Q.tailVector_ne] at hu
  exact Q.tailVector_not_mem hu

theorem tail_mean_finite :
    Integrable id (Q.system.resolution.diagonalMeasure Q.tail) :=
  (Q.integrable_energy_iff _).mpr Q.tail_mem_common

theorem tail_variance_infinite :
    distributionVariance (Q.system.resolution.diagonalMeasure Q.tail) = ⊤ :=
  not_ne_iff.mp (mt (spectral_variance_finite_iff Q.hamiltonian.op
    Q.hamiltonian.isSelfAdjoint_op Q.tail).mp Q.tail_not_mem)

theorem tail_nowhere_differentiable (t : ℝ) :
    ¬ DifferentiableAt ℝ (fun r => Spectral.evolve Q.hamiltonian.op
        Q.hamiltonian.isSelfAdjoint_op Q.actionScale r Q.tail) t :=
  mt (Spectral.domain_iff_differentiable Q.hamiltonian.op
    Q.hamiltonian.isSelfAdjoint_op Q.actionScale Q.tail t).mpr Q.tail_not_mem

end Oscillator

end QM.Wave
