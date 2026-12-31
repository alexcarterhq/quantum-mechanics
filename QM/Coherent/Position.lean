module

public import QM.Coherent.Motion
public import QM.Coherent.Gaussian
public import QM.Wave
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identifying the position representation

Convergence in L² supplies an almost-everywhere convergent subsequence.
The Hermite generating function fixes its pointwise limit.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open Filter MeasureTheory QuantumMechanics.OneDimension
open scoped Topology

variable (B : HilbertBasis ℕ ℂ QM.Wave.Hilbert) (R : HarmonicOscillator)
  (hB : ∀ n, ⇑(B n) =ᵐ[volume] R.eigenfunction n)

include hB in
theorem inBasis_gaussian_ae (α : ℂ) : ⇑(inBasis B α) =ᵐ[volume] gaussian R α := by
  let v : ℕ → QM.Wave.Hilbert := fun n => amplitude α n • B n
  have hv : ∀ᵐ x ∂volume, ∀ n, v n x = amplitude α n * R.eigenfunction n x := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_smul (amplitude α n) (B n), hB n] with x h₁ h₂
    change (amplitude α n • B n : QM.Wave.Hilbert) x = _
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  have hpartial : ∀ᵐ x ∂volume, ∀ k : ℕ,
      (∑ n ∈ Finset.range k, v n : QM.Wave.Hilbert) x = ∑ n ∈ Finset.range k, v n x := by
    rw [ae_all_iff]
    exact fun k => Lp.coeFn_fun_finsetSum (Finset.range k) v
  have hlim : Tendsto (fun k => ∑ n ∈ Finset.range k, v n) atTop
      (𝓝 (inBasis B α)) := (state_series B α).tendsto_sum_nat
  obtain ⟨s, hs, h⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [h, hv, hpartial] with x hx hvx hpx
  apply tendsto_nhds_unique hx
  simpa only [hpx, hvx, Function.comp_def] using
    ((gaussian_series R α x).tendsto_sum_nat.comp hs.tendsto_atTop)

include hB in
theorem gaussian_memLp (α : ℂ) : MemLp (gaussian R α) 2 volume :=
  (Lp.memLp (inBasis B α)).ae_eq (inBasis_gaussian_ae B R hB α)

include hB in
theorem gaussian_normalized (α : ℂ) : ∫ x, ‖gaussian R α x‖ ^ 2 = 1 := by
  have h := QM.Wave.born_mass (inBasis B α)
  rw [QM.Wave.born_congr (inBasis_gaussian_ae B R hB α),
    QM.Wave.born_real (gaussian_memLp B R hB α) MeasurableSet.univ,
    setIntegral_univ, norm_inBasis, one_pow] at h
  exact h

end QM.Coherent
end
