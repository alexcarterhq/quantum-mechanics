module

public import QM.WaveOperators.RadialFactor
import Mathlib.Tactic.Ring

/-!
# Explicit spectral transforms of radial generating packets

For either time direction the divided packet has transform `C(ξ)/D(z,ρ)`,
where `D` is the integrating factor and `C` is independent of `z`.
The ordinary packet uses its logarithmic derivative. The proof first
solves the vector-valued equation on each compact frequency annulus,
then removes the localization by a countable exhaustion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.Laplace

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
variable (V : RadialTransform A)
local notation "a" => kineticCoeff A

theorem transformed_hasDerivAt {z : ℂ} (hz : z ∈ right) :
    HasDerivAt (fun w => V.map (source A P w)) (-V.map (packet A P z)) z := by
  rw [← map_neg]
  exact V.map.hasFDerivAt.comp_hasDerivAt z (source_hasDerivAt A P hz)

theorem transform_logDerivative_real {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ξ ∂volume, V.map (packet A P x) ξ =
      logDerivative A V.k l x (waveNumber ξ) * V.map (source A P x) ξ := by
  filter_upwards [transform_real A P V hx,ae_nonzero] with ξ h hξ
  have hz : (x : ℂ) ∈ right := hx
  have he : ((particle A).energy ξ : ℂ) + (a : ℂ) * (x : ℂ) ^ 2 =
      (a : ℂ) * ((waveNumber ξ : ℂ)^2 + (x : ℂ)^2) := by
    rw [energy_waveNumber,Complex.ofReal_mul,Complex.ofReal_pow,mul_add]
  have hn : (a : ℂ) * ((waveNumber ξ : ℂ)^2 + (x : ℂ)^2) ≠ 0 := by
    rw [← pole_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (kineticCoeff_pos A).ne')
      (mul_ne_zero (pole_ne hz _) (pole_ne hz _))
  rw [he] at h
  apply mul_left_cancel₀ hn
  rw [h,← mul_assoc,logDerivative_cancel A V.k l hz (waveNumber_pos hξ)]

variable {S : Set ℝ} (hs : IsCompact S) (h : S ⊆ Ioi 0)

def localized (z : ℂ) : H :=
  (factorField A V.k l h).op hs z (V.map (source A P z))

theorem localized_hasDerivAt {z : ℂ} (hz : z ∈ right) :
    HasDerivAt (localized A P V hs h)
      ((derivativeField A V.k l h).op hs z (V.map (source A P z)) +
       (factorField A V.k l h).op hs z (-V.map (packet A P z))) z :=
  (factorField A V.k l h).moving_derivative (derivativeField A V.k l h) hs
    (fun _ hw ρ _ => factor_deriv A V.k l hw ρ) hz (transformed_hasDerivAt A P V hz)

theorem localized_deriv_ae {z : ℂ} (hz : z ∈ right) :
    deriv (localized A P V hs h) z =ᵐ[volume] fun ξ =>
      S.indicator (factor A V.k l z) (waveNumber ξ) *
        (logDerivative A V.k l z (waveNumber ξ) * V.map (source A P z) ξ -
          V.map (packet A P z) ξ) := by
  rw [(localized_hasDerivAt A P V hs h hz).deriv]
  let f := factorField A V.k l h
  let g := derivativeField A V.k l h
  let u := V.map (source A P z)
  let v := V.map (packet A P z)
  filter_upwards [Lp.coeFn_add (g.op hs z u) (f.op hs z (-v)),
    g.op_ae hs hz u, f.op_ae hs hz (-v),Lp.coeFn_neg v] with ξ he hg hf hn
  change (g.op hs z u + f.op hs z (-v) : H) ξ = _
  rw [he,Pi.add_apply,hg,hf,hn,Pi.neg_apply]
  by_cases hr : waveNumber ξ ∈ S
  · simp only [indicator_of_mem hr,f,g,factorField,derivativeField,u,v]
    ring
  · simp only [indicator_of_notMem hr,zero_mul,add_zero]

theorem localized_analytic : AnalyticOnNhd ℂ (localized A P V hs h) right :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (localized_hasDerivAt A P V hs h hz).differentiableAt.differentiableWithinAt)
    right_open

theorem localized_zero : EqOn (deriv (localized A P V hs h)) 0 right := by
  apply right_identity (localized_analytic A P V hs h).deriv analyticOnNhd_const
  intro x hx
  change deriv (localized A P V hs h) x = (0 : H)
  apply Lp.ext
  filter_upwards [localized_deriv_ae A P V hs h (z := x) hx,
    transform_logDerivative_real A P V hx,Lp.coeFn_zero ℂ 2 (volume : Measure (Space 3))]
    with ξ hξ he hz
  rw [hξ,he,sub_self,mul_zero,hz]
  rfl

theorem localized_const {z w : ℂ} (hz : z ∈ right) (hw : w ∈ right) :
    localized A P V hs h z = localized A P V hs h w :=
  right_open.is_const_of_deriv_eq_zero right_convex.isPreconnected
    (localized_analytic A P V hs h).differentiableOn (localized_zero A P V hs h) hz hw

include hs h in
theorem on_window {z : ℂ} (hz : z ∈ right) :
    ∀ᵐ ξ ∂volume, waveNumber ξ ∈ S →
      factor A V.k l z (waveNumber ξ) * V.map (source A P z) ξ =
        factor A V.k l (κ A) (waveNumber ξ) * V.map (source A P (κ A)) ξ ∧
      V.map (packet A P z) ξ =
        logDerivative A V.k l z (waveNumber ξ) * V.map (source A P z) ξ := by
  have hw : (κ A : ℂ) ∈ right := κ_pos A
  have he := (factorField A V.k l h).op_ae hs hz (V.map (source A P z))
  change localized A P V hs h z =ᵐ[volume] _ at he
  rw [localized_const A P V hs h hz hw] at he
  have hd := localized_deriv_ae A P V hs h hz
  rw [show deriv _ z = (0 : H) from localized_zero A P V hs h hz] at hd
  filter_upwards [he,(factorField A V.k l h).op_ae hs hw (V.map (source A P (κ A))),hd,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Space 3))] with ξ h₁ h₂ h₃ h₀ hξ
  rw [indicator_of_mem hξ] at h₁ h₂ h₃
  refine ⟨h₁.symm.trans h₂,?_⟩
  rw [h₀,Pi.zero_apply] at h₃
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₃.symm).resolve_left (factor_ne A V.k l hz _))).symm

def amplitude (ξ : Space 3) : ℂ :=
  factor A V.k l (κ A) (waveNumber ξ) * V.map (PartialWave.weighted A P 0) ξ

theorem on_ray {z : ℂ} (hz : z ∈ right) :
    ∀ᵐ ξ ∂volume,
      V.map (source A P z) ξ = amplitude A P V ξ / factor A V.k l z (waveNumber ξ) ∧
      V.map (packet A P z) ξ =
        logDerivative A V.k l z (waveNumber ξ) * V.map (source A P z) ξ := by
  have he (n m : ℕ) := on_window A P V
    (S := Icc (1 / ((n : ℝ) + 1)) (m : ℝ)) isCompact_Icc
      (fun _ hx => lt_of_lt_of_le (by positivity) hx.1) hz
  filter_upwards [ae_nonzero,ae_all_iff.mpr fun n => ae_all_iff.mpr (he n)] with ξ hξ hw
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (waveNumber_pos hξ)
  obtain ⟨m,hm⟩ := exists_nat_gt (waveNumber ξ)
  obtain ⟨h₁,h₂⟩ := hw n m ⟨hn.le,hm.le⟩
  rw [source_anchor] at h₁
  exact ⟨(eq_div_iff (factor_ne A V.k l hz _)).mpr ((mul_comm _ _).trans h₁), h₂⟩

/-- Joint formula for the two distorted transforms and the plain transform. -/
theorem packet_transform {z : ℂ} (hz : z ∈ right) :
    V.map (packet A P z) =ᵐ[volume] fun ξ =>
      amplitude A P V ξ *
        (logDerivative A V.k l z (waveNumber ξ) / factor A V.k l z (waveNumber ξ)) := by
  filter_upwards [on_ray A P V hz] with ξ hξ
  rw [hξ.2,hξ.1]
  ring

end QM.WaveOperators.Dollard.Laplace
