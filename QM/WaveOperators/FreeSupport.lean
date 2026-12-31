module

public import QM.WaveOperators.RayAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spectral measure class of exponentially decaying free packets

In positive dimension any nonzero L² packet with an exponential envelope
has kinetic spectral measure equivalent to Lebesgue measure on the positive
half-line. An analytic Fourier ray through a point with nonzero amplitude
detects every positive-energy set of positive measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace FourierTransform

namespace QM.WaveOperators

variable {n : ℕ}

theorem density_null_ae (x : SpaceDHilbertSpace n) {S : Set (Space n)}
    (hs : MeasurableSet S) (hz : density x S = 0) :
    ∀ᵐ p ∂volume, p ∈ S → x p = 0 := by
  have hi : IntegrableOn (fun p => ‖x p‖ ^ 2) S := (Lp.memLp x).norm.integrable_sq.integrableOn
  have he : (∫ p in S, ‖x p‖ ^ 2) = 0 := by
    rw [← density_real x hs, Measure.real, hz, ENNReal.toReal_zero]
  rw [← ae_restrict_iff' hs]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he] with p hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

private theorem ae_scale {S : Set (Space n)} (hs : MeasurableSet S)
    (ht : ∀ᵐ p ∂volume, p ∈ S) :
    ∀ᵐ p : Space n ∂volume, ∀ᵐ r : ℝ ∂volume, r • p ∈ S := by
  have hm : MeasurableSet {x : Space n × ℝ | x.2 • x.1 ∈ S} :=
    hs.preimage (show Measurable (fun x : Space n × ℝ => x.2 • x.1) by fun_prop)
  rw [Measure.ae_ae_comm hm]
  have hr : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
    simp [ae_iff]
  filter_upwards [hr] with r h
  exact (Measure.quasiMeasurePreserving_smul volume h).ae ht

namespace Particle

variable (P : Particle)

private theorem energy_scale (r : ℝ) (p : Space n) :
    P.energy (r • p) = r ^ 2 * P.energy p := by
  rw [energy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, energy]
  ring

private theorem of_scale_null {p : Space n} (hp : p ≠ 0) {S : Set ℝ}
    (hs : ∀ᵐ r : ℝ ∂volume, P.energy (r • p) ∉ S) :
    volume (S ∩ Ici 0) = 0 := by
  let e := P.energy p
  have he : 0 < e := mul_pos P.scale_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))
  let g := fun r : ℝ => r ^ 2 * e
  have hg : ∀ᵐ r : ℝ ∂volume, g r ∉ S := by simpa only [g, e, energy_scale] using hs
  have hn : volume (g ⁻¹' S) = 0 := by simpa only [ae_iff, not_not, preimage] using hg
  have hd : DifferentiableOn ℝ g (g ⁻¹' S) := by unfold g; fun_prop
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd hn)
  rintro a ⟨has, ha⟩
  have ht : g (Real.sqrt (a / e)) = a := by
    unfold g
    rw [Real.sq_sqrt (div_nonneg ha he.le), div_mul_cancel₀ _ he.ne']
  exact ⟨_, show g (Real.sqrt (a / e)) ∈ S from ht.symm ▸ has, ht⟩

/-- The entire nonnegative energy measure class occurs in any nonzero
packet satisfying the envelope bound. -/
theorem free_dominates [Nontrivial (Space n)] {c : ℝ} {f : Space n → ℂ}
    (h : ExponentialEnvelope f c) (x : SpaceDHilbertSpace n)
    (hf : x =ᵐ[volume] f) (hx : x ≠ 0) :
    (volume : Measure ℝ).restrict (Ici 0) ≪
      (Spectral.resolution (P.free n) (P.free_selfAdjoint n)).diagonalMeasure x := by
  rw [P.energy_map]
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hnull
  have hm := hS.preimage (P.energy_continuous n).measurable
  rw [Measure.map_apply (P.energy_continuous n).measurable hS] at hnull
  rw [Measure.restrict_apply hS]
  let B := {p : Space n | P.energy p ∈ S → 𝓕 f p = 0}
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner h.integrable
  have hb : MeasurableSet B := by
    have he : B = (P.energy ⁻¹' S)ᶜ ∪ (𝓕 f) ⁻¹' {0} := by
      ext p
      simp only [B, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff,
        imp_iff_not_or]
    rw [he]
    exact hm.compl.union ((measurableSet_singleton _).preimage hc.measurable)
  have hfreq := forward_ae h.integrable x hf
  have ht : ∀ᵐ p ∂volume, p ∈ B := by
    filter_upwards [density_null_ae _ hm hnull, hfreq] with p hp hp'
    exact fun hs => hp'.symm.trans (hp hs)
  have h0 : ∀ᵐ p : Space n ∂volume, p ≠ 0 := by simp [ae_iff]
  obtain ⟨p,hp,hp',hp''⟩ : ∃ p : Space n, p ≠ 0 ∧ 𝓕 f p ≠ 0 ∧
      ∀ᵐ r : ℝ ∂volume, r • p ∈ B := by
    by_contra hnone
    apply hx
    apply (fourierUnitary n).injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [h0, hfreq, ae_scale hb ht, Lp.coeFn_zero ℂ 2 (volume : Measure (Space n))]
      with p hp h₁ h₂ h₃
    exact h₁.trans ((of_not_not fun hn => hnone ⟨p,hp,hn,h₂⟩).trans h₃.symm)
  apply P.of_scale_null hp
  filter_upwards [hp'', h.ae_nonzero p hp'] with r hr hr'
  exact fun he => hr' (hr he)

end Particle
end QM.WaveOperators
