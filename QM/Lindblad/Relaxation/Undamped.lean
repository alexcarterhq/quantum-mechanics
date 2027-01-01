module

public import QM.Lindblad.Relaxation.Dissipation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Strict loss along every nonzero centered orbit

If the quadratic form never decreased, jump commutators would vanish
on the whole orbit. Such orbits form an invariant subspace. A nonzero
complex invariant subspace contains an eigenvector, contradicting the
absence of centered peripheral modes.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

theorem observable_add_op (t : ℝ) (B C : Mat d) :
    M.observable t (B+C) = M.observable t B + M.observable t C :=
  map_add (MatrixMap.dual (M.flow t).toLinearMap) B C

theorem observable_smul (t : ℝ) (z : ℂ) (B : Mat d) :
    M.observable t (z • B) = z • M.observable t B :=
  map_smul (MatrixMap.dual (M.flow t).toLinearMap) z B

theorem observable_zero_op (t : ℝ) : M.observable t 0 = 0 :=
  map_zero (MatrixMap.dual (M.flow t).toLinearMap)

theorem observable_mean {ρ : MState d} (h : M.Stationary ρ) (B : Mat d) (t : ℝ) :
    (ρ.m * M.observable t B).trace = (ρ.m * B).trace := by
  rw [← M.flow_duality, (M.flow_fixed_iff _).mpr ((M.stationary_iff ρ).mp h)]

def undamped (ρ : MState d) : Submodule ℂ (Mat d) where
  carrier := {B | (ρ.m * B).trace = 0 ∧
    ∀ t : ℝ, 0 ≤ t → ∀ i, Commute (M.observable t B) (M.jump i)}
  zero_mem' := by
    refine ⟨by simp, fun t _ i => ?_⟩
    rw [M.observable_zero_op]
    exact Commute.zero_left _
  add_mem' := by
    intro B C hb hc
    refine ⟨?_, fun t ht i => ?_⟩
    · rw [mul_add, Matrix.trace_add, hb.1, hc.1, zero_add]
    rw [M.observable_add_op]
    exact (hb.2 t ht i).add_left (hc.2 t ht i)
  smul_mem' := by
    intro z B hb
    refine ⟨?_, fun t ht i => ?_⟩
    · rw [mul_smul_comm, Matrix.trace_smul, hb.1, smul_zero]
    rw [M.observable_smul]
    exact (hb.2 t ht i).smul_left z

theorem undamped_invariant {ρ : MState d} (h : M.Stationary ρ)
    {B : Mat d} (hb : B ∈ M.undamped ρ) {t : ℝ} (ht : 0 ≤ t) :
    M.observable t B ∈ M.undamped ρ := by
  refine ⟨(M.observable_mean h _ _).trans hb.1, ?_⟩
  intro s hs i
  rw [← M.observable_add]
  exact hb.2 (t+s) (add_nonneg ht hs) i

theorem undamped_generator {ρ : MState d} (h : M.Stationary ρ)
    {B : Mat d} (hb : B ∈ M.undamped ρ) : M.heisenberg B ∈ M.undamped ρ := by
  have ht := (M.observable_derivative B 0).tendsto_slope_zero_right
  simp only [zero_add, M.observable_zero] at ht
  refine (M.undamped ρ).isClosed_of_finiteDimensional.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← Complex.coe_smul]
  exact (M.undamped ρ).smul_mem _ ((M.undamped ρ).sub_mem
    (M.undamped_invariant h hb (show 0 < t from ht).le) hb)

theorem undamped_eigenvalue {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    {B : Mat d} (hb : B ∈ M.undamped ρ) (hne : B ≠ 0) {z : ℂ}
    (he : M.heisenberg B = z • B) : star z = -z := by
  have hc := hb.2 0 le_rfl
  rw [M.observable_zero] at hc
  have ht := M.stationary_trace h (Bᴴ * B)
  rw [M.dissipation_zero hc, he, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    ← add_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul] at ht
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp ht).resolve_right (fun hz => hne (faithful_square hp hz)))

theorem undamped_bot {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) : M.undamped ρ = ⊥ := by
  by_contra hn
  have : Nontrivial (M.undamped ρ) := Submodule.nontrivial_iff_ne_bot.mpr hn
  let D : Module.End ℂ (M.undamped ρ) :=
    (MatrixMap.dual M.generator.toLinearMap).restrict (fun _ hb => M.undamped_generator h hb)
  obtain ⟨z,hz⟩ := D.exists_eigenvalue
  obtain ⟨B,hB⟩ := hz.exists_hasEigenvector
  have he : M.heisenberg B.val = z • B.val := congrArg Subtype.val hB.apply_eq_smul
  have hne : B.val ≠ 0 := fun hb => hB.2 (Subtype.ext hb)
  exact hne (M.centered_peripheral_zero h hp hc B.property.1
    (M.undamped_eigenvalue h hp B.property hne he) he)

theorem constant_quadratic_zero {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {B : Mat d} (hb : (ρ.m * B).trace = 0)
    (he : ∀ t : ℝ, 0 ≤ t → quadratic ρ (M.observable t B) = quadratic ρ B) : B = 0 := by
  suffices hB : B ∈ M.undamped ρ by
    rwa [M.undamped_bot h hp hc, Submodule.mem_bot] at hB
  refine ⟨hb, fun t ht => (M.dissipationRate_zero hp _).mp ?_⟩
  have hd := (M.quadratic_derivative h B t).tendsto_slope_zero_right
  apply neg_eq_zero.mp
  refine tendsto_nhds_unique hd (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he _ (add_nonneg ht (show 0 < s from hs).le), he _ ht, sub_self, smul_zero]

end Model

end QM.Lindblad
end
