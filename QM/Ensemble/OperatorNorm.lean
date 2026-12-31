module

public import QM.Ensemble.Gibbs

/-!
# Operator norm of a diagonal preparation
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : Wave.EnergyBasis ι H) (p : ι → ℝ) (hs : Summable p) (hn : ∀ j, 0 ≤ p j)
include hs hn

theorem diagonal_coefficient (v : H) (i : ι) :
    B.modes.repr (toOperator (mixture B.modes p) v) i = (p i : ℂ) * B.modes.repr v i := by
  have hd := (mixture_nonneg _ _ B.modes.orthonormal.norm_eq_one hs hn).isSelfAdjoint.adjoint_eq
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← adjoint_inner_left,
    hd,operator_mode _ _ B.modes.orthonormal hs,inner_smul_left,Complex.conj_ofReal]

theorem diagonal_norm_le {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, p i ≤ C) :
    ‖toOperator (mixture B.modes p)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg v))
  rw [mul_pow]
  refine hasSum_le ?_ (B.probability_hasSum _) ((B.probability_hasSum v).mul_left (C^2))
  intro i
  rw [Wave.EnergyBasis.probability,diagonal_coefficient B p hs hn,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hn i),mul_pow,Wave.EnergyBasis.probability]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn i) (hb i) 2) (sq_nonneg _)

theorem diagonal_norm (i : ι) (hi : ∀ j, p j ≤ p i) :
    ‖toOperator (mixture B.modes p)‖ = p i := by
  refine le_antisymm (diagonal_norm_le B p hs hn (hn i) hi) ?_
  have he := (toOperator (mixture B.modes p)).le_opNorm (B.modes i)
  rwa [operator_mode _ _ B.modes.orthonormal hs,norm_smul,B.modes.orthonormal.norm_eq_one,
    mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i)] at he

end QM.Ensemble
