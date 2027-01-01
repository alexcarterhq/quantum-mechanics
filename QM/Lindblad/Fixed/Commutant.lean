module

public import QM.Lindblad.Fixed.Dissipation
import Mathlib.Tactic.Module

/-!
# Fixed observables in the presence of a faithful stationary state

An eigenoperator of the Heisenberg generator with purely imaginary
eigenvalue commutes with every jump and its adjoint. In particular
the fixed algebra is precisely the joint commutant including H.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

def NoiseCommutant (B : Mat d) : Prop :=
  ∀ i, Commute B (M.jump i) ∧ Commute B (M.jump i)ᴴ

def JointCommutant (B : Mat d) : Prop := Commute B M.H ∧ M.NoiseCommutant B

theorem heisenberg_of_commute {B : Mat d} (h : M.NoiseCommutant B) :
    M.heisenberg B =
      (Complex.I / (M.hbar.val : ℂ)) • (M.H * B - B * M.H) := by
  have hc : Commute B M.loss :=
    Commute.sum_right _ _ _ (fun i _ => (h i).2.mul_right (h i).1)
  have he : (∑ i, (M.jump i)ᴴ * B * M.jump i) = B * M.loss := by
    rw [loss, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (h i).2.eq, mul_assoc]
  rw [heisenberg_eq, he, drift_adjoint, drift, sub_mul, mul_sub, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    ← (show Commute B M.loss from hc).eq, neg_div]
  module

theorem eigen_commutes {ρ : MState d} (hρ : M.Stationary ρ) (hp : ρ.m.PosDef)
    {B : Mat d} {z : ℂ} (hz : star z = -z) (he : M.heisenberg B = z • B) :
    ∀ i, Commute B (M.jump i) := by
  have hd := M.dissipation B B
  rw [he, Matrix.conjTranspose_smul, hz, smul_mul_assoc, mul_smul_comm, neg_smul,
    sub_neg_eq_add, add_sub_cancel_right] at hd
  have ht := M.stationary_trace hρ (Bᴴ * B)
  rw [hd] at ht
  exact fun i => sub_eq_zero.mp (faithful_sum hp (fun i => B * M.jump i - M.jump i * B) ht i)

theorem peripheral_iff {ρ : MState d} (hρ : M.Stationary ρ) (hp : ρ.m.PosDef)
    (B : Mat d) {z : ℂ} (hz : star z = -z) :
    M.heisenberg B = z • B ↔ M.NoiseCommutant B ∧
      (Complex.I / (M.hbar.val : ℂ)) • (M.H * B - B * M.H) = z • B := by
  constructor
  · intro he
    have he' : M.heisenberg Bᴴ = star z • Bᴴ := by
      rw [heisenberg_adjoint, he, Matrix.conjTranspose_smul]
    have hz' : star (star z) = -star z := by rw [star_star, hz, neg_neg]
    have hc : M.NoiseCommutant B := by
      intro i
      refine ⟨M.eigen_commutes hρ hp hz he i, ?_⟩
      have hi := (M.eigen_commutes hρ hp hz' he' i).eq
      have hc' := congrArg Matrix.conjTranspose hi
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at hc'
      exact hc'.symm
    exact ⟨hc, (M.heisenberg_of_commute hc).symm.trans he⟩
  rintro ⟨hc,hb⟩
  exact (M.heisenberg_of_commute hc).trans hb

theorem commutant_fixed {B : Mat d} (h : M.JointCommutant B) : M.heisenberg B = 0 := by
  rw [M.heisenberg_of_commute h.2, h.1.eq, sub_self, smul_zero]

theorem fixed_iff {ρ : MState d} (hρ : M.Stationary ρ) (hp : ρ.m.PosDef)
    (B : Mat d) : M.heisenberg B = 0 ↔ M.JointCommutant B := by
  refine ⟨fun he => ?_, M.commutant_fixed⟩
  have hz : star (0:ℂ) = -0 := by simp
  have hh := (M.peripheral_iff hρ hp B hz).mp (by rwa [zero_smul])
  have hn : Complex.I / (M.hbar.val : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr M.hbar.property.ne')
  have hb := hh.2
  rw [zero_smul, smul_eq_zero, or_iff_right hn] at hb
  exact ⟨(sub_eq_zero.mp hb).symm, hh.1⟩

theorem frigerio {ρ : MState d} (hρ : M.Stationary ρ) (hp : ρ.m.PosDef)
    (B : Mat d) : (∀ t : ℝ, M.observable t B = B) ↔ M.JointCommutant B := by
  rw [M.conserved_iff, M.fixed_iff hρ hp]

end Model

end QM.Lindblad
end
