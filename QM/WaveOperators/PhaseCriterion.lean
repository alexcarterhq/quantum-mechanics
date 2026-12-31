module

public import QM.WaveOperators.Sommerfeld

/-!
# A one-vector criterion for the Coulomb scattering phase

The incoming spectral transform of the cyclic Sturm vector generates the
whole free angular channel. An equality of its two spectral transforms
up to a bounded function of energy therefore identifies the scattering
operator on every radial profile.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants QM.Spectral
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "T" => Coulomb.hamiltonian A
local notation "hT" => Coulomb.closure_self_adjoint A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3
local notation "R" => particle A

theorem back_generator (x : (T).domain) :
    ∃ hx : back A d x ∈ (K).domain, K ⟨_,hx⟩ = back A d (T x) :=
  generator_of_evolve (ha := hK) (hb := hT) (h := ℏ) (back A d)
    (fun t y => (back_intertwines A d t y).symm) x

/-- A spectral transform, with the strength of the potential represented
in its diagonalization identity. The ordinary Fourier transform has `k=0`. -/
structure RadialTransform where
  map : H →L[ℂ] H
  k : ℝ
  spectral : ∀ x : (T).domain, map (K ⟨_,mem_free A x⟩ - (k : ℂ) • quotient A x) =ᵐ[volume]
    fun ξ => ((R).energy ξ : ℂ) * map x ξ

def plain : RadialTransform A where
  map := (F).toLinearIsometry.toContinuousLinearMap
  k := 0
  spectral x := by
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
    exact (R).fourier_free ⟨_,mem_free A x⟩

def distorted : RadialTransform A where
  map := (F).toLinearIsometry.toContinuousLinearMap.comp (back A d)
  k := A.k
  spectral x := by
    obtain ⟨hx,he⟩ := back_generator A d x
    rw [← action]
    change F (back A d (T x)) =ᵐ[volume] _
    rw [← he]
    exact (R).fourier_free ⟨_,hx⟩

theorem distorted_evolve (r : ℝ) (y : H) :
    (distorted A d).map ((atom A).U r y) =ᵐ[volume]
      fun ξ => phase ℏ r ((R).energy ξ) * (distorted A d).map y ξ := by
  change F (back A d ((atom A).U r y)) =ᵐ[volume] _
  rw [back_intertwines]
  exact (R).free_frequency _ _

namespace PartialWave

variable {l : ℕ} (P : harmonicSubmodule 3 l)

theorem phase_criterion (p : Channel.BorelMultiplier)
    (h : (distorted A .outgoing).map (weighted A P 0) =ᵐ[volume] fun ξ =>
      p.val ((R).energy ξ) * (distorted A .incoming).map (weighted A P 0) ξ)
    {x : H} (hx : x ∈ space A P) : S A x = p.operator K hK x := by
  let v := weighted A P 0
  have hv : back A .outgoing v = p.operator K hK (back A .incoming v) := by
    apply (F).injective
    apply Lp.ext
    exact h.trans ((R).fourier_multiplier_ae p _).symm
  let C := back A .outgoing - (p.operator K hK).comp (back A .incoming)
  have hle : eventSpan T hT v ≤ C.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) C.isClosed_ker
    rintro _ ⟨B,hb,rfl⟩
    change back A .outgoing (Spectral.event T hT B v) -
      p.operator K hK (back A .incoming (Spectral.event T hT B v)) = 0
    rw [back_event A .outgoing hb, back_event A .incoming hb, hv, p.commutes K hK hb, sub_self]
  have hc : space A P ≤ C.ker := (cyclic A P).trans
    ((resolventSpan_le_eventSpan T hT (anchor_resolvent A) v).trans hle)
  have he : back A .outgoing (wave A .incoming x) =
      p.operator K hK (back A .incoming (wave A .incoming x)) :=
    sub_eq_zero.mp (hc (wave_mem A P .incoming hx))
  rwa [back_apply, ← S_apply] at he

end PartialWave
end QM.WaveOperators.Dollard
