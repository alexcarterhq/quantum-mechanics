module

public import QM.Measurement
public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Complete

/-!
# Ensembles with summable weights in the trace norm
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (x : ι → H) (p : ι → ℝ)

/-- The prepared vectors may overlap. All uses below assume summability
and the normalization hypotheses in the corresponding results. -/
def mixture : TraceClass H := ∑' i, (p i : ℂ) • rankOne (x i) (x i)

theorem term_norm (hx : ∀ i, ‖x i‖ = 1) (i : ι) :
    ‖(p i : ℂ) • rankOne (x i) (x i)‖ = |p i| := by
  rw [norm_smul,norm_rankOne,hx,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem mixture_hasSum (hx : ∀ i, ‖x i‖ = 1) (hp : Summable p) :
    HasSum (fun i => (p i : ℂ) • rankOne (x i) (x i)) (mixture x p) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [term_norm x p hx] using hp.abs

theorem operator_hasSum (hx : ∀ i, ‖x i‖ = 1) (hp : Summable p) :
    HasSum (fun i => (p i : ℂ) • InnerProductSpace.rankOne ℂ (x i) (x i))
      (toOperator (mixture x p)) := by
  simpa only [map_smul,toOperatorL_apply,toOperator_rankOne] using
    (mixture_hasSum x p hx hp).mapL toOperatorL

theorem mixture_nonneg (hx : ∀ i, ‖x i‖ = 1) (hp : Summable p) (hn : ∀ i, 0 ≤ p i) :
    0 ≤ toOperator (mixture x p) := by
  refine (operator_hasSum x p hx hp).nonneg fun i => ?_
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (x i)).smul_of_nonneg
      (Complex.nonneg_iff.mpr ⟨hn i,rfl⟩))

/-- Trace duality against an arbitrary bounded operator. -/
theorem trace_pairing (hx : ∀ i, ‖x i‖ = 1) (hp : Summable p) (A : H →L[ℂ] H) :
    HasSum (fun i => (p i : ℂ) * ⟪x i,A (x i)⟫_ℂ) (trace (A • mixture x p)) := by
  let L : TraceClass H →L[ℂ] StrongDual ℂ (H →L[ℂ] H) :=
    ⟨traceFunctional,isometry_traceFunctional.continuous⟩
  have hh := ((mixture_hasSum x p hx hp).mapL L).mapL
    (ContinuousLinearMap.apply ℂ ℂ A)
  rw [← traceFunctional_apply]
  change HasSum _ (L (mixture x p) A)
  refine hh.congr_fun fun i => ?_
  simp only [map_smul,smul_eq_mul]
  exact congrArg ((p i : ℂ) * ·) (trace_smul_rankOne A (x i) (x i)).symm

theorem mixture_trace (hx : ∀ i, ‖x i‖ = 1) {r : ℝ} (hp : HasSum p r) :
    trace (mixture x p) = (r : ℂ) := by
  have hh := trace_pairing x p hx hp.summable (1 : H →L[ℂ] H)
  simp only [one_smul,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hx,one_pow,
    RCLike.ofReal_one,mul_one] at hh
  exact hh.unique (Complex.hasSum_ofReal.mpr hp)

/-- A positive normalized preparation as a genuine density operator. -/
def state (hx : ∀ i, ‖x i‖ = 1) (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1) :
    DensityOperator H :=
  ⟨mixture x p,mixture_nonneg x p hx hp.summable hn,
    (mixture_trace x p hx hp).trans Complex.ofReal_one⟩

end QM.Ensemble
