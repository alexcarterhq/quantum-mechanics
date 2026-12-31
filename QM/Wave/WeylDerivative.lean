module

public import QM.Wave.WeakCCR

/-!
# Differentiation along phase-space lines

On the common domain, differentiating the strongly continuous Weyl
displacements yields the infinitesimal generators in every direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ComplexInnerProductSpace Topology

namespace QM.Wave

private theorem scale_derivative {f : ℝ → Hilbert} {v : Hilbert}
    (h : HasDerivAt f v 0) (r : ℝ) :
    HasDerivAt (fun t => f (r * t)) (r • v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => r * t) r 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul r
  have hh : HasDerivAt f v (r * 0) := by rwa [mul_zero]
  exact hh.scomp 0 hd

/-- A product rule at the identity for a strongly continuous family of
unitaries. Only the derivative on the fixed initial vector is needed. -/
theorem unitary_action_derivative (A : ℝ → Hilbert ≃ₗᵢ[ℂ] Hilbert)
    (hc : Continuous fun u : ℝ × Hilbert => A u.1 u.2)
    (h₀ : ∀ φ, A 0 φ = φ)
    {f : ℝ → Hilbert} {ψ v w : Hilbert}
    (hf : HasDerivAt f v 0) (hψ : f 0 = ψ) (ha : HasDerivAt (fun t => A t ψ) w 0) :
    HasDerivAt (fun t => A t (f t)) (v + w) 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv : Tendsto (fun t => A t (slope f 0 t)) (𝓝[≠] 0) (𝓝 (A 0 v)) :=
    (hc.tendsto (0, v)).comp (ht.prodMk_nhds hf.tendsto_slope)
  rw [h₀] at hv
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hv.add ha.tendsto_slope).congr' (Eventually.of_forall fun t => ?_)
  change A t (slope f 0 t) + slope (fun r => A r ψ) 0 t =
    slope (fun r => A r (f r)) 0 t
  have hreal (r : ℝ) (φ : Hilbert) : A t (r • φ) = r • A t φ :=
    ((A t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r φ
  simp only [slope_def_module, hψ]
  rw [hreal, _root_.map_sub, ← smul_add, sub_add_sub_cancel]

namespace FreeParticle

variable (P : FreeParticle)

/-- Derivative of a Weyl displacement along any line through the origin. -/
theorem displacement_derivative_zero {ψ : Hilbert} (hx : ψ ∈ position.domain)
    (hp : ψ ∈ P.momentumOperator.domain) (a p : ℝ) :
    HasDerivAt (fun t => P.displacement (a * t) (p * t) ψ)
      ((Complex.I / P.hbar) • ((p : ℂ) • position ⟨ψ, hx⟩ -
        (a : ℂ) • P.momentumOperator ⟨ψ, hp⟩)) 0 := by
  let T := fun t : ℝ => translation (a / 2 * t)
  let B := fun t : ℝ => P.boost (p * t)
  have hscale (c : ℝ) : Continuous (fun u : ℝ × Hilbert => (c * u.1, u.2)) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hT := translation_jointly_continuous.comp (hscale (a / 2))
  have hB := P.boost_jointly_continuous.comp (hscale p)
  simp only [Function.comp_def] at hT hB
  have ht (φ : Hilbert) : T 0 φ = φ := by simp [T]
  have hb (φ : Hilbert) : B 0 φ = φ := by simp [B]
  have dT := scale_derivative (P.translation_derivative_zero hp) (a / 2)
  have dB := scale_derivative (P.boost_derivative_zero hx) p
  have dBT := unitary_action_derivative B hB hb dT (ht ψ) dB
  have d := unitary_action_derivative T hT ht dBT (by exact (congrArg (B 0) (ht ψ)).trans (hb ψ)) dT
  convert d using 1
  · funext t
    rw [P.displacement_apply, show a * t / 2 = a / 2 * t by ring]
  · have hreal (r : ℝ) (u : Hilbert) : r • u = (r : ℂ) • u := (Complex.coe_smul r u).symm
    rw [add_right_comm, ← add_smul, add_halves, add_comm, hreal p, hreal a,
      neg_div, neg_smul, smul_neg, ← sub_eq_add_neg,
      smul_sub, smul_comm (p : ℂ), smul_comm (a : ℂ)]

end FreeParticle

end QM.Wave
