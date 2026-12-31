module

public import QM.WaveOperators.DollardBound
public import QM.WaveOperators.FlightRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The chirp generator and a logarithmic moment estimate

Fourier inversion turns multiplication by `−π‖q‖²` into `Δ/(4π)`.
On a compact smooth frequency test away from zero, the Dollard phase
therefore costs at most a quadratic polynomial in the logarithm of time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Real
open scoped Topology InnerProductSpace FourierTransform SchwartzMap ContDiff Laplacian

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3

theorem chirp_transform (f : 𝓢(Space 3, ℂ)) (q : Space 3) :
    (((4 * π)⁻¹ : ℝ) : ℂ) * 𝓕⁻ (Δ f) q = (phaseSymbol q : ℂ) * 𝓕⁻ f q := by
  change (((4 * π)⁻¹ : ℝ) : ℂ) * 𝓕 (Δ f) (-q) = (phaseSymbol q : ℂ) * 𝓕 f (-q)
  have ht : (fun x : Space 3 => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq,
    _root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, phaseSymbol, norm_neg]
  simp only [Complex.real_smul]
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring

theorem chirp_moment_ae (f : 𝓢(Space 3, ℂ)) :
    (((4 * π)⁻¹ : ℝ) : ℂ) • (F).symm (schwartzIncl volume (Δ f)) =ᵐ[volume]
      fun q => (phaseSymbol q : ℂ) * (F).symm (schwartzIncl volume f) q := by
  rw [fourierUnitary_symm_apply, schwartzIncl_fourierInv_eq]
  filter_upwards [Lp.coeFn_smul (((4 * π)⁻¹ : ℝ) : ℂ) (schwartzIncl volume (𝓕⁻ (Δ f))),
    incl_ae (𝓕⁻ (Δ f)), incl_ae (𝓕⁻ f)] with q hs h₁ h₂
  rw [hs, Pi.smul_apply, smul_eq_mul, h₁, fourierUnitary_symm_apply, schwartzIncl_fourierInv_eq,
    h₂, chirp_transform]

/-- The chirp group acts on the actual domain of its generator. -/
theorem chirp_domain (f : 𝓢(Space 3, ℂ)) :
    (F).symm (schwartzIncl volume f) ∈ (multiplier phaseSymbol).domain :=
  (mem_multiplier _).mpr ((Lp.memLp _).ae_eq (chirp_moment_ae f))

theorem chirp_moment_norm (f : 𝓢(Space 3, ℂ)) :
    ‖multiplier phaseSymbol ⟨_, chirp_domain f⟩‖ =
      (4 * π)⁻¹ * ‖schwartzIncl volume (Δ f)‖ := by
  have he : multiplier phaseSymbol ⟨_, chirp_domain f⟩ =
      (((4 * π)⁻¹ : ℝ) : ℂ) • (F).symm (schwartzIncl volume (Δ f)) :=
    Lp.ext ((multiplier_apply _).trans (chirp_moment_ae f).symm)
  rw [he, norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem chirp_graph_error (a : ℝ) (u : (multiplier (phaseSymbol (n := 3))).domain) :
    ‖(chirp 3).U a u - (u : H)‖ ≤ |a| * ‖multiplier phaseSymbol u‖ := by
  have he : ‖|a| • multiplier phaseSymbol u‖ = |a| * ‖multiplier phaseSymbol u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
  rw [← he]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub ((chirp 3).U a u) (u : H), chirp_ae a (u : H),
    Lp.coeFn_smul |a| (multiplier phaseSymbol u), multiplier_apply u] with q h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, ← sub_one_mul, norm_mul, h₃, Pi.smul_apply, norm_smul, h₄,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs,
    phaseSymbol, abs_mul, abs_neg, abs_of_pos pi_pos, abs_of_nonneg (sq_nonneg ‖q‖)]
  refine (mul_le_mul_of_nonneg_right (chirpFactor_error a q) (norm_nonneg _)).trans_eq ?_
  ring

namespace Test

variable (u : Test) (A : HydrogenAtom 3) (d : Direction)

def momentBound : ℝ := (4 * π)⁻¹ * u.laplaceBound A

theorem momentBound_nonneg : 0 ≤ u.momentBound A :=
  mul_nonneg (by positivity) (u.laplaceBound_nonneg A)

theorem profile_domain (t : ℝ) :
    (F).symm (profile A d u.vector t) ∈ (multiplier phaseSymbol).domain := by
  rw [profile, ← u.twist_vector]
  exact chirp_domain _

theorem profile_bound (t : ℝ) :
    ‖multiplier phaseSymbol ⟨_, u.profile_domain A d t⟩‖ ≤
      (1 + Real.log t ^ 2) * u.momentBound A := by
  let r := d.time (Real.log t)
  have hr : r ^ 2 = Real.log t ^ 2 := by unfold r; cases d <;> simp [Direction.time]
  have he : (⟨_, u.profile_domain A d t⟩ : (multiplier phaseSymbol).domain) =
      ⟨_, chirp_domain (u.twist A r).schwartz⟩ := by
    apply Subtype.ext
    change (F).symm (profile A d u.vector t) = (F).symm (u.twist A r).vector
    rw [u.twist_vector]
    rfl
  rw [he, chirp_moment_norm, momentBound, ← hr, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (u.laplace_bound A r) (by positivity)

end Test
end QM.WaveOperators.Dollard
