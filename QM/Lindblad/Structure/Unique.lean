module

public import QM.Lindblad.Structure.Gauge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Uniqueness in the traceless gauge

At fixed ℏ the generator determines the energy and the CP gain map.
Individual jump lists are allowed to differ, even in length.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Structure

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem contract_add (A B : Mat (d × d)) :
    contract (A + B) = contract A + contract B := by
  ext i j
  simp [contract, Finset.sum_add_distrib]

theorem contract_left (A : Mat d) :
    contract (choi (left A)) = (Fintype.card d : ℂ) • A := by
  ext i j
  simp [contract, choi_left]

theorem contract_adjoint (A : Mat d) :
    contract ((choi (left A))ᴴ) = star A.trace • (1 : Mat d) := by
  ext i j
  by_cases hij : i = j <;>
    simp [contract, Matrix.conjTranspose_apply, choi_left, Matrix.trace,
      hij, star_sum]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Model d ι} {N : Model d κ}

omit [DecidableEq d] in
theorem trace_drift (hM : Traceless M) : star M.drift.trace = M.drift.trace := by
  rw [← Matrix.trace_conjTranspose, M.drift_adjoint]
  simp only [Model.drift, Matrix.trace_sub, Matrix.trace_smul, hM.1, smul_zero]

theorem contract_generator (hM : Traceless M) :
    contract (choi M.generator) =
      (Fintype.card d : ℂ) • M.drift + M.drift.trace • (1 : Mat d) := by
  rw [Model.generator, map_add, map_add, contract_add, contract_add, choi_right_adjoint,
    contract_left, contract_adjoint, trace_drift hM, contract_kraus M.gain_apply]
  simp [hM.2]

theorem trace_contract_generator (hM : Traceless M) :
    (contract (choi M.generator)).trace =
      2 * (Fintype.card d : ℂ) * M.drift.trace := by
  rw [contract_generator hM, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  ring

theorem drift_unique [Nonempty d] (hM : Traceless M) (hN : Traceless N)
    (he : M.generator = N.generator) : M.drift = N.drift := by
  have hn : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht := trace_contract_generator hM
  rw [he, trace_contract_generator hN] at ht
  have htr := mul_left_cancel₀ (mul_ne_zero two_ne_zero hn) ht
  have hc := contract_generator hM
  rw [he, contract_generator hN, htr] at hc
  exact (smul_right_inj hn).mp (add_right_cancel hc).symm

theorem gain_unique [Nonempty d] (hM : Traceless M) (hN : Traceless N)
    (he : M.generator = N.generator) : M.gain = N.gain := by
  have hd := drift_unique hM hN he
  rw [Model.generator, Model.generator, hd] at he
  exact add_left_cancel he

omit [DecidableEq d] in
theorem drift_difference (M : Model d ι) :
    M.drift - M.driftᴴ = (2 * (-Complex.I / (M.hbar.val : ℂ))) • M.H := by
  rw [M.drift_adjoint, Model.drift]
  module

theorem energy_unique [Nonempty d] (hM : Traceless M) (hN : Traceless N)
    (he : M.generator = N.generator) (hh : M.hbar = N.hbar) : M.H = N.H := by
  have hd := drift_difference M
  rw [drift_unique hM hN he, drift_difference, hh] at hd
  have hn : (N.hbar.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr N.hbar.property.ne'
  exact (smul_right_inj (mul_ne_zero two_ne_zero
    (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hn))).mp hd.symm

end Structure

end QM.Lindblad
end
