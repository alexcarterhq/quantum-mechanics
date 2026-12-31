module

public import QM.Scattering.Transmission
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Continuity at the top of the barrier

The separate formulas have an apparent 0/0 at E=V₀. The two quotients
sinh(y)/y and sin(y)/y tend to one as y tends to zero. The common limit
equals the transmission obtained by matching the affine interior solution.
-/

@[expose] public section
noncomputable section
namespace QM.Scattering.Problem

open Filter Set
open scoped Topology

variable (P : Problem)

/-- Change only the incident energy while retaining the mass, potential and ℏ. -/
def atEnergy (e : ℝ) (he : 0 < e) : Problem := {P with E := e, energy_pos := he}

/-- Physical response on positive energies, extended by zero outside that domain. -/
def transmissionAt (e : ℝ) : ℝ :=
  if he : 0 < e then (P.atEnergy e he).transmission else 0

theorem transmissionAt_self : P.transmissionAt P.E = P.transmission := by
  rw [transmissionAt, dite_eq_left P.energy_pos]
  rfl

theorem transmissionAt_threshold (hv : 0 < P.Q.V₀) :
    P.transmissionAt P.Q.V₀ =
      (1 + P.Q.m * P.Q.V₀ * P.width ^ 2 / (2 * P.hbar ^ 2))⁻¹ := by
  rw [transmissionAt, dite_eq_left hv]
  exact (P.atEnergy P.Q.V₀ hv).transmission_threshold rfl

private def gapArgument (e : ℝ) : ℝ :=
  Real.sqrt (2 * P.Q.m * |P.Q.V₀ - e|) / P.hbar * P.width

private def shape (e : ℝ) : ℝ :=
  if e < P.Q.V₀ then Real.sinh (P.gapArgument e) / P.gapArgument e
  else Real.sin (P.gapArgument e) / P.gapArgument e

private theorem gapArgument_pos {e : ℝ} (he : e ≠ P.Q.V₀) : 0 < P.gapArgument e :=
  mul_pos (div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two P.Q.hm)
    (abs_pos.mpr (sub_ne_zero.mpr he.symm)))) P.hbar_pos) P.width_pos

private theorem gapArgument_limit :
    Tendsto P.gapArgument (𝓝[≠] P.Q.V₀) (𝓝[≠] 0) := by
  have hc : Continuous P.gapArgument := by
    unfold gapArgument
    fun_prop
  have he : P.gapArgument P.Q.V₀ = 0 := by simp [gapArgument]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [← he]
    exact (hc.tendsto P.Q.V₀).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (P.gapArgument_pos he).ne'

private theorem shape_limit : Tendsto P.shape (𝓝[≠] P.Q.V₀) (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_sinh 0)).congr
      fun _ => by simp [slope_def_field]
  exact Tendsto.if' (p := fun e => e < P.Q.V₀) (hs.comp P.gapArgument_limit)
    (Real.tendsto_sin_div_nhdsNE_zero.comp P.gapArgument_limit)

private theorem interior_at_energy (e : ℝ) (he : 0 < e) (hne : e ≠ P.Q.V₀) :
    (P.atEnergy e he).modes.S P.width = P.width * P.shape e := by
  let B := P.atEnergy e he
  rcases lt_or_gt_of_ne hne with h | h
  · have hb : B.E < B.Q.V₀ := h
    have hy : P.gapArgument e = B.κ * P.width := by
      rw [gapArgument, abs_of_pos (sub_pos.mpr h)]
      rfl
    rw [B.modes_below hb, shape, ite_eq_left h, hy]
    change Real.sinh (B.κ * P.width) / B.κ = _
    field_simp [P.width_pos.ne', (B.κ_pos hb).ne']
  · have hb : B.Q.V₀ < B.E := h
    have hy : P.gapArgument e = B.p * P.width := by
      rw [gapArgument, abs_of_neg (sub_neg.mpr h), neg_sub]
      rfl
    rw [B.modes_above hb, shape, ite_eq_right h.not_gt, hy]
    change Real.sin (B.p * P.width) / B.p = _
    field_simp [P.width_pos.ne', (B.p_pos hb).ne']

private theorem transmissionAt_ne (e : ℝ) (he : 0 < e) (hne : e ≠ P.Q.V₀) :
    P.transmissionAt e =
      (1 + (P.Q.m * P.Q.V₀ ^ 2 / (2 * P.hbar ^ 2 * e)) * (P.width * P.shape e) ^ 2)⁻¹ := by
  rw [transmissionAt, dite_eq_left he, transmission_modes, contrast_sq]
  change (1 + (P.Q.m * P.Q.V₀ ^ 2 / (2 * P.hbar ^ 2 * e)) *
    ((P.atEnergy e he).modes.S P.width) ^ 2)⁻¹ = _
  rw [P.interior_at_energy e he hne]

/-- Two-sided continuity of the physical transmission at a positive threshold. -/
theorem continuousAt_threshold (hv : 0 < P.Q.V₀) : ContinuousAt P.transmissionAt P.Q.V₀ := by
  rw [continuousAt_iff_punctured_nhds, P.transmissionAt_threshold hv]
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] P.Q.V₀) (𝓝 P.Q.V₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : 0 < 2 * P.hbar ^ 2 := mul_pos zero_lt_two (pow_pos P.hbar_pos 2)
  have hc : Tendsto (fun e => P.Q.m * P.Q.V₀ ^ 2 / (2 * P.hbar ^ 2 * e))
      (𝓝[≠] P.Q.V₀) (𝓝 (P.Q.m * P.Q.V₀ / (2 * P.hbar ^ 2))) := by
    have hn : Tendsto (fun _ : ℝ => P.Q.m * P.Q.V₀ ^ 2)
        (𝓝[≠] P.Q.V₀) (𝓝 (P.Q.m * P.Q.V₀ ^ 2)) := tendsto_const_nhds
    have ht := hn.div (hi.const_mul (2 * P.hbar ^ 2)) (mul_pos hd hv).ne'
    have he : P.Q.m * P.Q.V₀ ^ 2 / (2 * P.hbar ^ 2 * P.Q.V₀) =
        P.Q.m * P.Q.V₀ / (2 * P.hbar ^ 2) := by
      field_simp [P.hbar_pos.ne', hv.ne']
    rw [he] at ht
    exact ht
  have h₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] P.Q.V₀) (𝓝 1) := tendsto_const_nhds
  have ht := h₁.add (hc.mul ((P.shape_limit.const_mul P.width).pow 2))
  have hpos : 0 < 1 + P.Q.m * P.Q.V₀ / (2 * P.hbar ^ 2) * (P.width * 1) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_pos (mul_pos P.Q.hm hv) hd).le (sq_nonneg _))
  have hlim := ht.inv₀ hpos.ne'
  have heval : (1 + P.Q.m * P.Q.V₀ / (2 * P.hbar ^ 2) * (P.width * 1) ^ 2)⁻¹ =
      (1 + P.Q.m * P.Q.V₀ * P.width ^ 2 / (2 * P.hbar ^ 2))⁻¹ := by
    rw [mul_one, div_mul_eq_mul_div]
  rw [heval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv)]
    with e hne he
  exact (P.transmissionAt_ne e he hne).symm

theorem threshold_limit (hv : 0 < P.Q.V₀) :
    Tendsto P.transmissionAt (𝓝 P.Q.V₀)
      (𝓝 ((1 + P.Q.m * P.Q.V₀ * P.width ^ 2 / (2 * P.hbar ^ 2))⁻¹)) := by
  rw [← P.transmissionAt_threshold hv]
  exact (P.continuousAt_threshold hv).tendsto

end QM.Scattering.Problem
end
