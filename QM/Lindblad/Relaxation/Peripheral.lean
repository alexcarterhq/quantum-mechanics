module

public import QM.Lindblad.Fixed

/-!
# A faithful unique stationary state excludes undamped oscillating modes

For a purely imaginary eigenvalue the Schwarz defect vanishes.
Under the scalar-commutant condition both B†B and BB† are scalar,
so cyclicity of the trace kills the remaining frequency.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

theorem dissipation_zero {B : Mat d} (hc : ∀ i, Commute B (M.jump i)) :
    M.heisenberg (Bᴴ * B) = (M.heisenberg B)ᴴ * B + Bᴴ * M.heisenberg B := by
  have hd := M.dissipation B B
  have hz (i : ι) : B * M.jump i - M.jump i * B = 0 := sub_eq_zero.mpr (hc i).eq
  simp only [hz, Matrix.conjTranspose_zero, zero_mul, Finset.sum_const_zero] at hd
  rw [sub_sub, sub_eq_zero] at hd
  exact hd

theorem peripheral_square {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    {B : Mat d} {z : ℂ} (hz : star z = -z) (he : M.heisenberg B = z • B) :
    M.heisenberg (Bᴴ * B) = 0 := by
  rw [M.dissipation_zero (M.eigen_commutes h hp hz he), he, Matrix.conjTranspose_smul,
    smul_mul_assoc, mul_smul_comm, hz, neg_smul, neg_add_cancel]

theorem peripheral_normal {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {B : Mat d} {z : ℂ}
    (hz : star z = -z) (he : M.heisenberg B = z • B) : B * Bᴴ = Bᴴ * B := by
  by_cases hb : B = 0
  · simp [hb]
  have he' : M.heisenberg Bᴴ = star z • Bᴴ := by
    rw [heisenberg_adjoint, he, Matrix.conjTranspose_smul]
  have hz' : star (star z) = -star z := by rw [star_star, hz, neg_neg]
  have h₁ := M.peripheral_square h hp hz he
  have h₂ := M.peripheral_square h hp hz' he'
  rw [Matrix.conjTranspose_conjTranspose] at h₂
  obtain ⟨a,ha⟩ := hc _ ((M.fixed_iff h hp _).mp h₁)
  obtain ⟨b,hb'⟩ := hc _ ((M.fixed_iff h hp _).mp h₂)
  have hab : b = a := by
    apply (smul_left_inj hb).mp
    have heq := mul_assoc B Bᴴ B
    rwa [ha, hb', smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at heq
  rw [ha,hb',hab]

theorem imaginary_eigenvalue_zero {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {B : Mat d} (hb : B ≠ 0) {z : ℂ}
    (hz : star z = -z) (he : M.heisenberg B = z • B) : z = 0 := by
  have hn := M.peripheral_normal h hp hc hz he
  have heq := (M.peripheral_iff h hp B hz).mp he
  have ht := congrArg (fun X : Mat d => (Bᴴ * X).trace) heq.2
  have htr : (Bᴴ * (M.H * B - B * M.H)).trace = 0 := by
    rw [mul_sub, Matrix.trace_sub, ← mul_assoc, Matrix.trace_mul_cycle, hn, mul_assoc, sub_self]
  rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, htr, smul_zero,
    smul_eq_mul] at ht
  have hneq : (Bᴴ * B).trace ≠ 0 := mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hb
  exact (mul_eq_zero.mp ht.symm).resolve_right hneq

theorem centered_peripheral_zero {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {B : Mat d} (hb : (ρ.m * B).trace = 0) {z : ℂ}
    (hz : star z = -z) (he : M.heisenberg B = z • B) : B = 0 := by
  by_contra hn
  rw [M.imaginary_eigenvalue_zero h hp hc hn hz he, zero_smul] at he
  obtain ⟨c, rfl⟩ := hc _ ((M.fixed_iff h hp B).mp he)
  rw [mul_smul_comm, mul_one, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one] at hb
  exact hn (by rw [hb, zero_smul])

end Model

end QM.Lindblad
end
