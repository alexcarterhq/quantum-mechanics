module

public import QM.WaveOperators.ChannelUnitary

/-!
# Fourier representation of bounded free observables

A bounded complex Borel function of free energy multiplies the cyclic
Fourier transform by its value at the dispersion relation. In a single
angular channel, scattering preserves even the full momentum law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace QM.Symmetry
open scoped Topology InnerProductSpace ENNReal

namespace QM.WaveOperators

namespace Channel.BorelMultiplier

variable (f : BorelMultiplier) {n : ℕ} {g : Space n → ℝ}
local notation "H" => SpaceDHilbertSpace n

theorem product_mem (hg : Measurable g) (v : H) :
    MemLp (fun ξ => f.val (g ξ) * v ξ) 2 volume := by
  obtain ⟨C,hC⟩ := f.bounded
  refine (Lp.memLp v).of_le_mul (c := C)
    ((f.measurable.comp hg).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  exact Eventually.of_forall fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-- A bounded multiplier evaluated on a fixed real coordinate. -/
def multiply (hg : Measurable g) : H →L[ℂ] H :=
  let M : H →ₗ[ℂ] H := {
    toFun v := (f.product_mem hg v).toLp _
    map_add' u v := by
      apply Lp.ext
      filter_upwards [(f.product_mem hg (u+v)).coeFn_toLp, Lp.coeFn_add u v,
        (f.product_mem hg u).coeFn_toLp, (f.product_mem hg v).coeFn_toLp,
        Lp.coeFn_add ((f.product_mem hg u).toLp _) ((f.product_mem hg v).toLp _)]
          with ξ h h' hu hv hs
      rw [h, h', hs, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
    map_smul' c u := by
      apply Lp.ext
      filter_upwards [(f.product_mem hg (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
        (f.product_mem hg u).coeFn_toLp, Lp.coeFn_smul c ((f.product_mem hg u).toLp _)]
          with ξ h h' hu hs
      simp only [RingHom.id_apply, h, h', hs, Pi.smul_apply, hu, smul_eq_mul, mul_left_comm] }
  M.mkContinuous f.bounded.choose (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(f.product_mem hg u).coeFn_toLp] with ξ h
    change ‖(f.product_mem hg u).toLp _ ξ‖ ≤ _
    rw [h,norm_mul]
    exact mul_le_mul_of_nonneg_right (f.bounded.choose_spec _) (norm_nonneg _))

theorem multiply_ae (hg : Measurable g) (v : H) :
    f.multiply hg v =ᵐ[volume] fun ξ => f.val (g ξ) * v ξ :=
  (f.product_mem hg v).coeFn_toLp

end Channel.BorelMultiplier

namespace Particle

variable (P : Particle) (f : Channel.BorelMultiplier) {n : ℕ}
local notation "H" => SpaceDHilbertSpace n
local notation "F" => fourierUnitary n
local notation "M" => Channel.BorelMultiplier.multiply f (Continuous.measurable
  (Particle.energy_continuous P n))
local notation "K" => Particle.free P n
local notation "hK" => Particle.free_selfAdjoint P n

theorem free_multiplier_expectation (x : H) :
    ⟪F x, M (F x)⟫_ℂ = ⟪x, f.operator K hK x⟫_ℂ := by
  rw [Channel.BorelMultiplier.operator, boundedFunction_expectation, P.energy_map,
    integral_map (P.energy_continuous n).measurable.aemeasurable
      f.measurable.aestronglyMeasurable, L2.inner_def]
  let v := F x
  have hm : AEMeasurable (fun ξ => ENNReal.ofReal (‖v ξ‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [density, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [f.multiply_ae (P.energy_continuous n).measurable v] with ξ hξ
  change ⟪v ξ, M v ξ⟫_ℂ = (ENNReal.ofReal (‖v ξ‖ ^ 2)).toReal • f.val (P.energy ξ)
  rw [hξ, RCLike.inner_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
  change _ * v ξ * (starRingEnd ℂ) (v ξ) = _
  rw [mul_assoc, Complex.mul_conj', Complex.ofReal_pow, mul_comm]

theorem fourier_multiplier (x : H) : F (f.operator K hK x) = M (F x) := by
  let C : H →L[ℂ] H := (F).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((M).comp (F).toLinearIsometry.toContinuousLinearMap)
  have he : C.toLinearMap = (f.operator K hK).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro y
    change ⟪C y, y⟫_ℂ = ⟪f.operator K hK y, y⟫_ℂ
    have hz : ⟪y, C y⟫_ℂ = ⟪y, f.operator K hK y⟫_ℂ := by
      change ⟪y, (F).symm (M (F y))⟫_ℂ = _
      rw [← (F).inner_map_map, (F).apply_symm_apply, P.free_multiplier_expectation]
    exact (inner_conj_symm (C y) y).symm.trans
      ((congrArg (starRingEnd ℂ) hz).trans (inner_conj_symm _ y))
  have h : (F).symm (M (F x)) = f.operator K hK x := DFunLike.congr_fun he x
  rw [← h, (F).apply_symm_apply]

theorem fourier_multiplier_ae (x : H) :
    F (f.operator K hK x) =ᵐ[volume] fun ξ => f.val (P.energy ξ) * F x ξ := by
  rw [P.fourier_multiplier]
  exact f.multiply_ae (P.energy_continuous n).measurable _

end Particle

open PhyslibAlpha.Hydrogen

namespace Dollard.PartialWave

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)

theorem phase_fourier :
    ∃ p : Channel.BorelMultiplier, (∀ r, ‖p.val r‖ = 1) ∧
      ∀ x ∈ space A P, F (S A x) =ᵐ[volume] fun ξ => p.val ((particle A).energy ξ) * F x ξ := by
  obtain ⟨p,hp,he⟩ := phase_exists A P
  refine ⟨p,hp,fun x hx => ?_⟩
  rw [he x hx]
  exact (particle A).fourier_multiplier_ae p x

theorem momentum_invariant {x : H} (hx : x ∈ space A P) :
    density (F (S A x)) = density (F x) := by
  obtain ⟨p,hp,he⟩ := phase_fourier A P
  apply withDensity_congr_ae
  filter_upwards [he x hx] with ξ hξ
  simp only [hξ, norm_mul, hp, one_mul]

theorem velocityLaw_invariant {x : H} (hx : x ∈ space A P) :
    (particle A).velocityLaw (S A x) = (particle A).velocityLaw x := by
  rw [Particle.velocityLaw, Particle.velocityLaw, momentum_invariant A P hx]

end Dollard.PartialWave
end QM.WaveOperators
