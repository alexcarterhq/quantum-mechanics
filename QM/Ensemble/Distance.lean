module

public import QM.Ensemble.Diagonal
import Mathlib.Tactic.Ring

/-!
# Trace distance in a common eigenbasis
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (p q : ι → ℝ)
  (hp : Summable p) (hq : Summable q) (hn : ∀ i, 0 ≤ p i) (hk : ∀ i, 0 ≤ q i)

include hp hq in
theorem sub_mode (i : ι) :
    toOperator (mixture b p - mixture b q) (b i) = ((p i - q i : ℝ) : ℂ) • b i := by
  change toOperator (mixture b p) (b i) - toOperator (mixture b q) (b i) = _
  rw [operator_mode _ p b.orthonormal hp,operator_mode _ q b.orthonormal hq,
    Complex.ofReal_sub,sub_smul]

include hp hq hn hk

theorem abs_difference :
    (mixture b p - mixture b q).abs = mixture b (fun i => |p i - q i|) := by
  let D := toOperator (mixture b p - mixture b q)
  let A := toOperator (mixture b (fun i => |p i - q i|))
  have hd : IsSelfAdjoint D :=
    (mixture_nonneg _ _ b.orthonormal.norm_eq_one hp hn).isSelfAdjoint.sub
      (mixture_nonneg _ _ b.orthonormal.norm_eq_one hq hk).isSelfAdjoint
  have hs : Summable (fun i => |p i - q i|) := (hp.sub hq).abs
  have ha : 0 ≤ A :=
    mixture_nonneg _ _ b.orthonormal.norm_eq_one hs (fun i => abs_nonneg _)
  have hsquare : A * A = D * D := by
    apply ext_modes b
    intro i
    change A (A (b i)) = D (D (b i))
    have ha' : A (b i) = ((|p i - q i| : ℝ) : ℂ) • b i :=
      operator_mode _ _ b.orthonormal hs i
    have hd' := sub_mode b p q hp hq i
    change D (b i) = _ at hd'
    rw [ha',hd',map_smul,map_smul,ha',hd',smul_smul,smul_smul,← pow_two,← pow_two,
      ← Complex.ofReal_pow,← Complex.ofReal_pow,sq_abs]
  apply toOperator_injective
  rw [toOperator_abs]
  change CFC.abs D = A
  exact (CFC.sqrt_sq _ (CFC.abs_nonneg D)).symm.trans (by
    rw [CFC.abs_sq,hd.star_eq]
    exact CFC.sqrt_unique hsquare ha)

/-- Twice the classical total variation equals the trace norm of the
difference. There is no finiteness assumption on the Hilbert basis. -/
theorem diagonal_distance :
    ‖mixture b p - mixture b q‖ = ∑' i, |p i - q i| := by
  have hs : Summable (fun i => |p i - q i|) := (hp.sub hq).abs
  rw [norm_eq_trace_abs,abs_difference b p q hp hq hn hk,
    mixture_trace _ _ b.orthonormal.norm_eq_one hs.hasSum,Complex.ofReal_re]

end QM.Ensemble
