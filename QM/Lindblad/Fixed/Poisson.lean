module

public import QM.Lindblad.Fixed.Commutant

/-!
# Scalar commutant, Poisson equation and uniqueness of the invariant state

For an invariant density ρ and scalar fixed algebra, every observable
centered in ρ is the image of a unique centered observable by the dual
generator. This gives uniqueness among all invariant densities.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

def ScalarCommutant : Prop :=
  ∀ B : Mat d, M.JointCommutant B → ∃ z : ℂ, B = z • (1 : Mat d)

def poisson (ρ : MState d) : Mat d →ₗ[ℂ] Mat d :=
  MatrixMap.dual M.generator.toLinearMap +
    ((Matrix.traceLinearMap d ℂ ℂ).comp (left ρ.m).toLinearMap).smulRight (1 : Mat d)

theorem poisson_apply (ρ : MState d) (B : Mat d) :
    M.poisson ρ B = M.heisenberg B + (ρ.m * B).trace • (1 : Mat d) := rfl

theorem poisson_mean {ρ : MState d} (h : M.Stationary ρ) (B : Mat d) :
    (ρ.m * M.poisson ρ B).trace = (ρ.m * B).trace := by
  rw [poisson_apply, mul_add, Matrix.trace_add, M.stationary_trace h, zero_add,
    mul_smul_comm, mul_one, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one]

theorem poisson_bijective {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) : Function.Bijective (M.poisson ρ) := by
  have hi : Function.Injective (M.poisson ρ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro B hB
    have ht := (M.poisson_mean h B).symm
    rw [hB, mul_zero, Matrix.trace_zero] at ht
    rw [poisson_apply, ht, zero_smul, add_zero] at hB
    obtain ⟨z,rfl⟩ := hc _ ((M.fixed_iff h hp B).mp hB)
    rw [mul_smul_comm, mul_one, Matrix.trace_smul, ρ.tr', smul_eq_mul, mul_one] at ht
    rw [ht, zero_smul]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem solve_poisson {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) (B : Mat d) :
    ∃! A : Mat d, (ρ.m * A).trace = 0 ∧
      M.heisenberg A = B - (ρ.m * B).trace • (1 : Mat d) := by
  obtain ⟨A,hA⟩ := (M.poisson_bijective h hp hc).2 (B - (ρ.m * B).trace • (1 : Mat d))
  have ht := (M.poisson_mean h A).symm
  rw [hA, mul_sub, Matrix.trace_sub, mul_smul_comm, mul_one, Matrix.trace_smul, ρ.tr',
    smul_eq_mul, mul_one, sub_self] at ht
  refine ⟨A, ⟨ht, ?_⟩, ?_⟩
  · rwa [poisson_apply, ht, zero_smul, add_zero] at hA
  rintro C ⟨ht',hc'⟩
  apply (M.poisson_bijective h hp hc).1
  rw [poisson_apply, hA, ht', zero_smul, add_zero, hc']

theorem kernel_scalar {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {X : Mat d} (hx : M.generator X = 0) :
    X = X.trace • ρ.m := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun B => ?_
  obtain ⟨A,hA,-⟩ := M.solve_poisson h hp hc B
  have ht := M.generator_duality X A
  rw [hx, zero_mul, Matrix.trace_zero, hA.2, mul_sub, Matrix.trace_sub,
    mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul] at ht
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_comm X.trace]
  exact sub_eq_zero.mp ht.symm

theorem unique_stationary {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {σ : MState d} (hσ : M.Stationary σ) : σ = ρ := by
  apply MState.ext_m
  have he := M.kernel_scalar h hp hc ((M.stationary_iff σ).mp hσ)
  rwa [σ.tr', one_smul] at he

end Model

end QM.Lindblad
end
