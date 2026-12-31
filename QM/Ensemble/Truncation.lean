module

public import QM.Ensemble.Mixture

/-!
# Exact truncation error and Born probabilities of an ensemble
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass ProbabilisticTheory
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (x : ι → H) (p : ι → ℝ)
variable (hx : ∀ i, ‖x i‖ = 1) (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1)

theorem state_born (e : (quantum H).Effect) :
    HasSum (fun i => p i * Measurement.born (Measurement.ketDensity (x i) (hx i)).toState e)
      (Measurement.born (state x p hx hn hp).toState e) := by
  simp only [Measurement.born_ketDensity]
  rw [Measurement.born_density,trace_mulRight]
  change HasSum _ (trace ((e : H →L[ℂ] H) • mixture x p)).re
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using!
    Complex.hasSum_re (trace_pairing x p hx hp.summable (e : H →L[ℂ] H))

theorem mixture_norm (hx : ∀ i, ‖x i‖ = 1) (hn : ∀ i, 0 ≤ p i)
    {r : ℝ} (hp : HasSum p r) : ‖mixture x p‖ = r := by
  rw [norm_eq_trace_of_nonneg (mixture_nonneg x p hx hp.summable hn),mixture_trace x p hx hp,
    Complex.ofReal_re]

include hx hn hp in
/-- Discarded terms form a positive operator. Its trace norm is exactly
the missing probability, even for a nonorthogonal family. -/
theorem truncation_error (F : Finset ι) :
    ‖mixture x p - ∑ i ∈ F, (p i : ℂ) • rankOne (x i) (x i)‖ = 1 - ∑ i ∈ F, p i := by
  let C := (↑F : Set ι)ᶜ
  have hh := (mixture_hasSum x p hx hp.summable).summable.sum_add_tsum_compl (s := F)
  have he : mixture x p - ∑ i ∈ F, (p i : ℂ) • rankOne (x i) (x i) =
      mixture (fun i : C => x i) (fun i : C => p i) :=
    sub_eq_iff_eq_add'.mpr hh.symm
  have hw : HasSum (fun i : C => p i) (1 - ∑ i ∈ F, p i) := by
    have ht := hp.summable.sum_add_tsum_compl (s := F)
    rw [hp.tsum_eq] at ht
    rw [sub_eq_iff_eq_add'.mpr ht.symm]
    exact (hp.summable.subtype (· ∈ C)).hasSum
  rw [he]
  exact mixture_norm (fun i : C => x i) (fun i : C => p i) (fun i => hx i) (fun i => hn i) hw

include hx hn hp in
/-- Truncating the state changes any bounded readout by at most its operator
norm times the missing mass. -/
theorem truncation_readout (F : Finset ι) (A : H →L[ℂ] H) :
    ‖trace (A • mixture x p) - ∑ i ∈ F, (p i : ℂ) * ⟪x i,A (x i)⟫_ℂ‖ ≤
      (1 - ∑ i ∈ F, p i) * ‖A‖ := by
  have he := norm_trace_smul_le_norm A
    (mixture x p - ∑ i ∈ F, (p i : ℂ) • rankOne (x i) (x i))
  let L : TraceClass H →L[ℂ] StrongDual ℂ (H →L[ℂ] H) :=
    ⟨traceFunctional,isometry_traceFunctional.continuous⟩
  let B := (ContinuousLinearMap.apply ℂ ℂ A).comp L
  have hterm (i : ι) : B ((p i : ℂ) • rankOne (x i) (x i)) =
      (p i : ℂ) * ⟪x i,A (x i)⟫_ℂ := by
    rw [map_smul,smul_eq_mul]
    exact congrArg ((p i : ℂ) * ·) (trace_smul_rankOne A (x i) (x i))
  change ‖B (mixture x p - ∑ i ∈ F, (p i : ℂ) • rankOne (x i) (x i))‖ ≤ _ at he
  rw [truncation_error x p hx hn hp,map_sub,map_sum] at he
  simp_rw [hterm] at he
  exact he

end QM.Ensemble
