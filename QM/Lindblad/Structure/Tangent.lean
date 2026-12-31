module

public import QM.Lindblad.Structure.Choi

/-!
# Conditional complete positivity of a channel tangent

For any path through the identity, only a right-hand derivative and
positive-time channel conditions near zero are needed. The Choi matrix
of the identity disappears on the complement of the identity direction.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Structure

variable {d : Type*} [Fintype d] [DecidableEq d]

structure Conditions (D : Super d) : Prop where
  trace : ∀ X, (D X).trace = 0
  hermitian : (choi D).IsHermitian
  positive : (complement d * choi D * complement d).PosSemidef

theorem tangent_conditions [Nonempty d] {F : ℝ → Super d} {D : Super d}
    (hd : Tendsto (fun t : ℝ => t⁻¹ • (F t - 1)) (𝓝[>] 0) (𝓝 D))
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), CP (F t) ∧ TP (F t)) :
    Conditions D := by
  have hc : Tendsto (fun t : ℝ => t⁻¹ • (choi (F t) - omega d)) (𝓝[>] 0) (𝓝 (choi D)) := by
    have he := ((choi (d := d)).continuous_of_finiteDimensional.tendsto D).comp hd
    simpa only [Function.comp_def, LinearMap.map_smul_of_tower, map_sub, omega] using he
  constructor
  · intro X
    let L := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ (Mat d) X)
    have ht := (L.continuous.tendsto D).comp hd
    refine tendsto_nhds_unique ht ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf] with t ht
    change 0 = ((t⁻¹ • (F t - 1)) X).trace
    have h : (F t X).trace = X.trace := ht.2 X
    rw [smul_apply, sub_apply, one_apply_eq_self, Matrix.trace_smul, Matrix.trace_sub, h,
      sub_self, smul_zero]
  · refine Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto hc ?_
    filter_upwards [hf] with t ht
    exact ((((cp_iff _).mp ht.1).isHermitian).sub (show (omega d).IsHermitian
      from omega_adjoint)).smul (show IsSelfAdjoint t⁻¹ from rfl)
  · have hp := (hc.const_mul (complement d)).mul_const (complement d)
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto hp ?_
    filter_upwards [hf, self_mem_nhdsWithin] with t ht hpos
    have ht' : 0 < t := hpos
    have hm := ((cp_iff _).mp ht.1).mul_mul_conjTranspose_same (complement d)
    rw [complement_adjoint] at hm
    change (complement d * (t⁻¹ • (choi (F t) - omega d)) * complement d).PosSemidef
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, complement_mul_omega, sub_zero]
    exact hm.smul (inv_nonneg.mpr ht'.le)

end Structure

end QM.Lindblad
end
