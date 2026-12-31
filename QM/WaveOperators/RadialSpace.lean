module

public import QM.WaveOperators.RadialChannel
import Mathlib.Tactic.Ring

/-!
# Density of positive real exponential packets in a radial channel

Orthogonality to all real packets implies orthogonality to their complex
continuation. Radial cyclicity then recovers every weighted polynomial
generator of the channel. In particular the channel is independent of
the mass and coupling used to construct it.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Complex
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.PartialWave

open Laplace

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)

def radialPart (l n : ℕ) (r : ℝ) : ℂ :=
  (↑(r⁻¹ * radialFactor (κ A) n (2*l+3-2) r : ℝ) : ℂ)

theorem radialPart_measurable (l n : ℕ) : Measurable (radialPart A l n) := by
  unfold radialPart radialFactor
  fun_prop

theorem weighted_radial (n : ℕ) :
    weighted A P n =ᵐ[volume] fun q => radialPart A l n ‖q‖ * (toFun P q : ℂ) := by
  refine (weighted_ae A P n).trans (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [radialWeight,shape,radialPart,← mul_assoc,Complex.ofReal_mul]

theorem kernel_orthogonal {y : H}
    (hy : ∀ x : ℝ, 0 < x → ⟪y,packet A P x⟫_ℂ = 0) {z : ℂ} (hz : z ∈ right) :
    ⟪y,packet A P z⟫_ℂ = 0 := by
  have hf := ((innerSL ℂ y).analyticOnNhd univ).comp (packet_analytic A P)
    (fun _ _ => mem_univ _)
  exact right_identity hf analyticOnNhd_const hy hz

theorem packet_character (t : ℝ) : Radial.op (Radial.character t) (packet A P (κ A)) =
    packet A P ((κ A : ℂ) - I * (t : ℂ)) := by
  have hz : 0 < ((κ A : ℂ) - I * (t : ℂ)).re := by simp [κ_pos A]
  apply Lp.ext
  filter_upwards [Radial.op_ae (Radial.character t) (packet A P (κ A)),
    packet_ae A P (z := κ A) (κ_pos A),packet_ae A P hz] with q h₁ h₂ h₃
  rw [h₁,h₂,h₃,kernel,kernel]
  rw [show -(((κ A : ℂ) - I*(t : ℂ)) * (‖q‖ : ℂ)) =
    (t : ℂ) * (‖q‖ : ℂ) * I + -((κ A : ℂ) * (‖q‖ : ℂ)) by ring,exp_add]
  simp only [Radial.character,mul_assoc]

theorem space_le_of_packet {L : Submodule ℂ H} (hc : IsClosed (L : Set H))
    (h : ∀ x : ℝ, 0 < x → packet A P x ∈ L) : space A P ≤ L := by
  let : CompleteSpace L := hc.completeSpace_coe
  have ht (t : ℝ) : Radial.op (Radial.character t) (packet A P (κ A)) ∈ L := by
    rw [packet_character,← Submodule.orthogonal_orthogonal L,Submodule.mem_orthogonal]
    intro y hy
    refine kernel_orthogonal A P (fun x hx => (Submodule.mem_orthogonal' _ _).mp hy _ (h x hx)) ?_
    change 0 < (_ : ℂ).re
    simp [κ_pos A]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨n,rfl⟩
  let g := fun r : ℝ => radialPart A l n r * exp ((κ A : ℂ) * (r : ℂ))
  have hg : Measurable g := (radialPart_measurable A l n).mul (by fun_prop)
  apply Radial.mem_of_character _ hc ht hg
  filter_upwards [weighted_radial A P n,packet_ae A P (z := κ A) (κ_pos A)] with q hw hp
  rw [hw,hp,kernel,exp_neg]
  unfold g
  rw [mul_assoc,← mul_assoc (exp _),mul_inv_cancel₀ (exp_ne_zero _),one_mul]

theorem packet_atom_eq (B : HydrogenAtom 3) {z : ℂ} (hz : z ∈ right) :
    packet A P z = packet B P z := by
  apply Lp.ext
  exact (packet_ae A P hz).trans (packet_ae B P hz).symm

theorem space_independent (B : HydrogenAtom 3) : space A P = space B P := by
  apply le_antisymm
  · apply space_le_of_packet A P (closed B P)
    intro x hx
    rw [packet_atom_eq A P B (z := x) hx]
    exact packet_mem B P hx
  · apply space_le_of_packet B P (closed A P)
    intro x hx
    rw [packet_atom_eq B P A (z := x) hx]
    exact packet_mem A P hx

theorem radial_operator {g : ℝ → ℂ} (hg : Measurable g) (B : H →L[ℂ] H)
    (hb : ∀ x : H, B x =ᵐ[volume] fun q => g ‖q‖ * x q) {x : H} (hx : x ∈ space A P) :
    B x ∈ space A P := by
  have hle : space A P ≤ (space A P).comap B.toLinearMap := by
    refine space_le_of_packet A P ((closed A P).preimage B.continuous) ?_
    intro t ht
    change B (packet A P t) ∈ space A P
    apply radial_mem A P (g := fun r => g r * exp (-((t : ℂ) * (r : ℂ)))) (hg.mul (by fun_prop))
    filter_upwards [hb (packet A P t),packet_ae A P (z := t) ht] with q he hp
    rw [he,hp,kernel,mul_assoc]
  exact hle hx

end QM.WaveOperators.Dollard.PartialWave
