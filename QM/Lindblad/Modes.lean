module

public import QM.Lindblad.Channel

/-! # Normal modes, operator-valued limits and convergence of states -/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem state_limit_iff {α : Type*} {l : Filter α} {f : α → MState d} {ρ : MState d} :
    Tendsto f l (𝓝 ρ) ↔ Tendsto (fun a => (f a).m) l (𝓝 ρ.m) := by
  have h : Continuous (MState.m (d := d)) :=
    HermitianMat.continuous_mat.comp MState.toMat_IsEmbedding.continuous
  have hi : Function.Injective (MState.m (d := d)) := fun _ _ e => MState.ext_m e
  exact (h.isClosedEmbedding hi).isEmbedding.tendsto_nhds_iff

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

theorem flow_eigenvector {X : Mat d} {z : ℂ} (he : M.generator X = z • X) (t : ℝ) :
    M.flow t X = Complex.exp (z * t) • X := by
  refine M.flow_eq (ρ := fun s => Complex.exp (z * s) • X) ?_ ?_ t
  · intro s
    rw [map_smul, he, smul_smul]
    have h : HasDerivAt (fun u : ℝ => z * u) z s := by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' s).ofReal_comp.const_mul z
    exact h.cexp.smul_const X
  simp

theorem flow_real_mode {X : Mat d} {a : ℝ} (he : M.generator X = (a : ℂ) • X) (t : ℝ) :
    M.flow t X = (Real.exp (a*t) : ℂ) • X := by
  rw [M.flow_eigenvector he, Complex.ofReal_exp, Complex.ofReal_mul]

theorem real_mode_decay {X : Mat d} {a : ℝ} (he : M.generator X = (a : ℂ) • X) (ha : a < 0) :
    Tendsto (fun t => M.flow t X) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => Real.exp (a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hc := (Complex.continuous_ofReal.tendsto 0).comp ht
  simp_rw [M.flow_real_mode he]
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_smul] using hc.smul_const X

open scoped NNReal

theorem attracts_unique {σ : MState d}
    (ht : ∀ ρ : MState d, Tendsto (fun t => M.channel t ρ) atTop (𝓝 σ))
    {ρ : MState d} (hρ : M.Stationary ρ) : ρ = σ := by
  have he := ht ρ
  rw [show (fun t => M.channel t ρ) = fun _ => ρ from funext hρ] at he
  exact tendsto_nhds_unique tendsto_const_nhds he

end Model

end QM.Lindblad
end
