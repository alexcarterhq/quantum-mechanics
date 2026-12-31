module

public import QM.Hubbard.DimerApproximation
import Mathlib.Tactic.Module

/-!
# Spin dynamics on the exchange time scale

We vary U at fixed nonzero hopping. Evolution from the spin register
converges in operator norm, uniformly on bounded exchange angles.
-/

@[expose] public section
noncomputable section
namespace QM.Hubbard

open Fermion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Dimer

open QM.BoseHubbard.Dimer (b b_sq b_norm_sq conj_b)

open Filter
open scoped Topology

def pulseTime (h : Hbar) (t U θ : ℝ) : ℝ := θ * h.val * U / (4*t^2)

def pulse (h : Hbar) (t U θ : ℝ) : Bell.Space →L[ℂ] Vec :=
  (Bounded.evolve h (H t U) (pulseTime h t U θ)).comp register.toContinuousLinearMap

def ideal (h : Hbar) (θ : ℝ) : Bell.Space →L[ℂ] Vec :=
  (Bounded.evolve h (effective 1) (θ*h.val)).comp register.toContinuousLinearMap

theorem pulse_apply (h : Hbar) (t U θ : ℝ) (v : Bell.Space) :
    pulse h t U θ v = Bounded.evolve h (H t U) (pulseTime h t U θ) (register v) := rfl

theorem scaled_phase (h : Hbar) {t U : ℝ} (ht : t ≠ 0) (hu : U ≠ 0) (θ : ℝ) :
    Spectral.phase h (-(4*t^2/U)) (pulseTime h t U θ) = Complex.exp (θ * Complex.I) := by
  have hh := Complex.ofReal_ne_zero.mpr h.property.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht
  have hu' := Complex.ofReal_ne_zero.mpr hu
  rw [Spectral.phase, pulseTime]
  push_cast
  congr 1
  field_simp

theorem ideal_apply (h : Hbar) (θ : ℝ) (v : Bell.Space) :
    ideal h θ v = overlap v • Complex.exp (θ * Complex.I) • singlet + spectator v := by
  have hh := Complex.ofReal_ne_zero.mpr h.property.ne'
  change Bounded.evolve h (effective 1) (θ*h.val) (register v) = _
  rw [effective_flow]
  have he : Spectral.phase h (-1) (θ * h.val) = Complex.exp (θ * Complex.I) := by
    rw [Spectral.phase]
    push_cast
    congr 1
    field_simp
  rw [he]

theorem ideal_scaled (h : Hbar) {t U : ℝ} (ht : t ≠ 0) (hu : U ≠ 0)
    (θ : ℝ) (v : Bell.Space) :
    ideal h θ v = Bounded.evolve h (effective (4*t^2/U)) (pulseTime h t U θ) (register v) := by
  rw [effective_flow, scaled_phase h ht hu, ideal_apply]

theorem pulse_bound (h : Hbar) {t U θ C : ℝ} (ht : t ≠ 0) (hu : 0 < U) (hc : |θ| ≤ C) :
    ‖pulse h t U θ - ideal h θ‖ ≤ 4 * |t| / U + 4*C*t^2/U^2 := by
  have hc' := (abs_nonneg θ).trans hc
  have hh := h.property
  have hs : |pulseTime h t U θ| ≤ C * h.val * U / (4*t^2) := by
    rw [pulseTime, abs_div, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hh,
      abs_of_nonneg (by positivity : 0 ≤ 4*t^2)]
    gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [sub_apply, pulse_apply, ideal_scaled h ht hu.ne']
  exact spin_approximation_window h ht hu hs v

theorem pulse_uniform (h : Hbar) {t : ℝ} (ht : t ≠ 0) (C : ℝ) :
    TendstoUniformlyOn (pulse h t) (ideal h) atTop {θ : ℝ | |θ| ≤ C} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ha : Tendsto (fun U : ℝ => 4 * |t| / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hb : Tendsto (fun U : ℝ => 4 * C * t^2 / U^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hc := ha.add hb
  rw [zero_add] at hc
  filter_upwards [eventually_gt_atTop (0 : ℝ), hc.eventually (gt_mem_nhds hε)] with U hu hb
  intro θ hθ
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (pulse_bound h ht hu hθ) hb

theorem pulse_limit (h : Hbar) {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    Tendsto (fun U => pulse h t U θ) atTop (𝓝 (ideal h θ)) :=
  (pulse_uniform h ht |θ|).tendsto_at (by simp)

theorem ideal_swap (h : Hbar) (v : Bell.Space) :
    ideal h Real.pi v = register (swapBits v) := by
  rw [ideal_apply, Complex.exp_pi_mul_I, register_swapBits]
  module

theorem ideal_sqrtSwap (h : Hbar) (v : Bell.Space) :
    ideal h (Real.pi / 2) v = register (sqrtSwap v) := by
  rw [ideal_apply, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
    register_split, smul_comm]
  simp only [overlap, spectator, sqrtSwap_apply, smul_smul]
  congr 1
  · congr 1
    ring
  congr 1 <;> ring

theorem strong_repulsion_swap (h : Hbar) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun U => pulse h t U Real.pi) atTop
      (𝓝 (register.toContinuousLinearMap.comp swapBits.toContinuousLinearMap)) := by
  convert pulse_limit h ht Real.pi using 3
  exact ContinuousLinearMap.ext fun v => (ideal_swap h v).symm

theorem strong_repulsion_sqrtSwap (h : Hbar) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun U => pulse h t U (Real.pi/2)) atTop
      (𝓝 (register.toContinuousLinearMap.comp sqrtSwap.toContinuousLinearMap)) := by
  convert pulse_limit h ht (Real.pi/2) using 3
  exact ContinuousLinearMap.ext fun v => (ideal_sqrtSwap h v).symm

end Dimer

end QM.Hubbard
end
