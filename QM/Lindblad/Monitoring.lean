module

public import QM.Lindblad.Escape

/-!
# Repeated rank-one monitoring of an open system

Each step consists of the physical channel followed by the accepted
projection. The trace of the unnormalized all-success branch for n
tests is computed before taking the frequent-measurement limit.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem project_ray (ψ : Ket d) (X : Mat d) :
    (MState.pure ψ).m * X * (MState.pure ψ).m =
      (X * (MState.pure ψ).m).trace • (MState.pure ψ).m := by
  let u := (ψ : d → ℂ)
  let v := ((ψ : Bra d) : d → ℂ)
  change Matrix.vecMulVec u v * X * Matrix.vecMulVec u v =
    (X * Matrix.vecMulVec u v).trace • Matrix.vecMulVec u v
  rw [mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, Matrix.trace_vecMulVec, dotProduct_comm]

namespace Model

variable {ι : Type*} [Fintype ι] (M : Model d ι)

def accept (ψ : Ket d) (s : ℝ≥0) : Super d :=
  sandwich (MState.pure ψ).m * M.flow s

theorem accept_cp (ψ : Ket d) (s : ℝ≥0) : CP (M.accept ψ s) :=
  cp_mul (cp_sandwich _) (M.flow_cp s.val_nonneg)

theorem accept_apply (ψ : Ket d) (s : ℝ≥0) (ρ : MState d) :
    M.accept ψ s ρ.m =
      (((returnTest ψ).measure (M.channel s ρ) true : ℝ) : ℂ) • (MState.pure ψ).m := by
  rw [accept, mul_apply_eq_comp, sandwich_apply, (MState.pure ψ).Hermitian.eq,
    project_ray, return_probability]
  exact congrArg (fun z : ℂ => z • (MState.pure ψ).m)
    (HermitianMat.inner_eq_trace_rc (M.channel s ρ).M (MState.pure ψ).M).symm

theorem accept_pow (ψ : Ket d) (s : ℝ≥0) (n : ℕ) :
    (M.accept ψ s ^ n) (MState.pure ψ).m =
      (((returnTest ψ).measure (M.channel s (MState.pure ψ)) true : ℝ) ^ n : ℂ) •
        (MState.pure ψ).m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, accept_apply, smul_smul]
    simp [pow_succ]

def survival (ψ : Ket d) (t : ℝ≥0) (n : ℕ) : ℝ :=
  ((M.accept ψ (t/n) ^ n) (MState.pure ψ).m).trace.re

theorem survival_eq (ψ : Ket d) (t : ℝ≥0) (n : ℕ) :
    M.survival ψ t n =
      ((returnTest ψ).measure (M.channel (t/n) (MState.pure ψ)) true : ℝ) ^ n := by
  rw [survival, accept_pow, Matrix.trace_smul, (MState.pure ψ).tr', smul_eq_mul, mul_one]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem survival_mem (ψ : Ket d) (t : ℝ≥0) (n : ℕ) :
    M.survival ψ t n ∈ Set.Icc (0:ℝ) 1 := by
  rw [survival_eq]
  have hp := ((returnTest ψ).measure (M.channel (t/n) (MState.pure ψ)) true).property
  exact ⟨pow_nonneg hp.1 _, pow_le_one₀ hp.1 hp.2⟩

theorem monitoring_limit (ψ : Ket d) (t : ℝ≥0) :
    Tendsto (M.survival ψ t) atTop (𝓝 (Real.exp (-M.escape (MState.pure ψ).m * t))) := by
  let F := M.weight (returnTest ψ) (MState.pure ψ) true
  have h₀ : F 0 = 1 := by
    have h := M.weight_eq 0 (returnTest ψ) (MState.pure ψ) true
    rwa [NNReal.coe_zero, M.channel_zero, CPTPMap.id_MState, return_self] at h
  have ht : HasDerivAt (fun u : ℝ => (t:ℝ)*u) (t:ℝ) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (t:ℝ)
  have hd : HasDerivAt F (-M.escape (MState.pure ψ).m) ((t:ℝ)*0) := by
    rw [mul_zero]
    exact M.return_derivative ψ
  have h := product_limit (F := fun s : ℝ => F ((t:ℝ)*s))
    (by rw [mul_zero, h₀]) (hd.comp 0 ht)
  rw [Real.exp_eq_exp_ℝ]
  refine h.congr fun n => ?_
  rw [survival_eq, ← M.weight_eq, NNReal.coe_div, NNReal.coe_natCast, div_eq_mul_inv]

theorem perfect_monitoring_iff (ψ : Ket d) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (M.survival ψ t) atTop (𝓝 1) ↔
      ∀ i, (1 - (MState.pure ψ).m) * M.jump i * (MState.pure ψ).m = 0 := by
  have he := M.monitoring_limit ψ t
  have hn : (t : ℝ) ≠ 0 := (show 0 < (t : ℝ) from ht).ne'
  rw [← M.escape_eq_zero]
  constructor
  · intro h
    have hp := tendsto_nhds_unique he h
    rw [Real.exp_eq_one_iff, mul_eq_zero, neg_eq_zero, or_iff_left hn] at hp
    exact hp
  intro h
  rwa [h, neg_zero, zero_mul, Real.exp_zero] at he

end Model

end QM.Lindblad
end
