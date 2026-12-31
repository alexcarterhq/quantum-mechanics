module

public import QM.Coulomb.Operator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Narrow Fourier packets for a nonrelativistic particle

A compactly supported smooth profile gives a Schwartz wave. Translation of
the profile in frequency space changes the phase but leaves its spatial
modulus unchanged. Localizing in frequency controls the kinetic residual.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Constants
open scoped SchwartzMap FourierTransform InnerProductSpace ContDiff Topology

variable {d : ℕ}

theorem schwartz_injective : Function.Injective (schwartzIncl (d := d) volume) := by
  intro f g h
  exact (schwartzEquiv volume).injective (Subtype.ext h)

theorem schwartz_norm_mono {f g : 𝓢(Space d, ℂ)} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, ‖f x‖ ≤ a * ‖g x‖) :
    ‖schwartzIncl volume f‖ ≤ a * ‖schwartzIncl volume g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, norm_schwartz_sq, norm_schwartz_sq, ← integral_const_mul]
  have hm := g.memLp 2 (by norm_num) volume
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  change ‖f x‖ ^ 2 ≤ a ^ 2 * ‖g x‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) _

/-- A smooth nonzero profile supported inside any prescribed frequency patch. -/
theorem local_profile (p : Space d) {S : Set (Space d)} (hs : S ∈ 𝓝 p) :
    ∃ f : 𝓢(Space d, ℂ), f p = 1 ∧ HasCompactSupport (⇑f) ∧
      Function.support (⇑f) ⊆ S := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have he : b p = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
  have hc : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (fun x => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hc.toSchwartzMap hd, ?_, hc, ?_⟩
  · change (b p : ℂ) = 1
    rw [he, Complex.ofReal_one]
  · intro x hx
    apply hsub
    change x ∈ Metric.ball p b.rOut
    rw [← b.support_eq]
    exact fun hzero => hx (show (b x : ℂ) = 0 by rw [hzero, Complex.ofReal_zero])

/-- A frequency shift contributes only a unit-modulus plane wave. -/
theorem translate_profile (f : 𝓢(Space d, ℂ)) (hf : HasCompactSupport (⇑f)) (p : Space d) :
    ∃ g : 𝓢(Space d, ℂ), (∀ ξ, g ξ = f (ξ+p)) ∧ ∀ x, ‖𝓕⁻ g x‖ = ‖𝓕⁻ f x‖ := by
  have hc : HasCompactSupport (fun ξ => f (ξ + p)) := hf.comp_homeomorph (Homeomorph.addRight p)
  have hd : ContDiff ℝ ∞ (fun ξ => f (ξ + p)) :=
    (f.smooth ⊤).comp (contDiff_id.add contDiff_const)
  refine ⟨hc.toSchwartzMap hd, fun _ => rfl, fun x => ?_⟩
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (-innerₗ (Space d)) (⇑f) p) x
  exact (congrArg norm he).trans (Circle.norm_smul _ _)

variable (Q : SpaceDQuantumSystem d)

theorem kineticValue_continuous : Continuous (kineticValue Q) := by
  unfold kineticValue momentumValue
  fun_prop

@[simp] theorem kineticValue_zero : kineticValue Q 0 = 0 := by simp [kineticValue, momentumValue]

/-- A local bound for the Fourier symbol becomes a relative L² error bound. -/
theorem packet_residual (f : 𝓢(Space d, ℂ)) (E : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ ξ ∈ Function.support (⇑f), |kineticValue Q ξ - E| ≤ a) :
    ‖Q.kineticOperator ⟨_, schwartz_kinetic Q (𝓕⁻ f)⟩ -
      (E : ℂ) • schwartzIncl volume (𝓕⁻ f)‖ ≤ a * ‖schwartzIncl volume (𝓕⁻ f)‖ := by
  obtain ⟨g, hg, hsym⟩ := kinetic_symbol Q (𝓕⁻ f)
  rw [hg, ← (fourierUnitary d).norm_map (_ - _),
    ← (fourierUnitary d).norm_map (schwartzIncl volume (𝓕⁻ f)), map_sub, map_smul,
    fourierUnitary_apply, fourierUnitary_apply, schwartzIncl_fourier_eq,
    schwartzIncl_fourier_eq, FourierInvPair.fourier_fourierInv_eq, ← map_smul, ← map_sub]
  apply schwartz_norm_mono ha
  intro ξ
  rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, hsym,
    FourierInvPair.fourier_fourierInv_eq, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases h : f ξ = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hs ξ h) (norm_nonneg _)

end QM.Coulomb
