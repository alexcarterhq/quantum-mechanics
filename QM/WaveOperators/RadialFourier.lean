module

public import QM.WaveOperators.RadialSpace

/-!
# Fourier invariance of each harmonic channel

A free evolution at the flight time with unit dilation factors into
the Fourier transform and two radial phases. This gives invariance
of the full channel under both Fourier directions without any
assumption about the normalization of spherical harmonics.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace Constants Complex
open PhyslibAlpha.Hydrogen

namespace QM.WaveOperators.Dollard.PartialWave

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3
local notation "R" => particle A
local notation "U₀" => Particle.reference (particle A) 3

theorem chirp_mem (t : ℝ) {x : H} (hx : x ∈ space A P) : (chirp 3).U t x ∈ space A P :=
  radial_operator A P (g := fun r => exp ((Real.pi : ℂ) * I * (t : ℂ) * (r : ℂ)^2))
    (by fun_prop) _ (chirp_ae t) hx

theorem chirp_mem_iff (t : ℝ) (x : H) :
    (chirp 3).U t x ∈ space A P ↔ x ∈ space A P := by
  refine ⟨fun h => ?_,chirp_mem A P t⟩
  simpa only [Dynamics.cancel] using chirp_mem A P (-t) h

theorem free_mem (t : ℝ) {x : H} (hx : x ∈ space A P) : (U₀).U t x ∈ space A P :=
  Channel.evolve_mem K hK (anchor_free A) (closed A P) (free_invariant A P) ℏ t hx

theorem free_mem_iff (t : ℝ) (x : H) : (U₀).U t x ∈ space A P ↔ x ∈ space A P := by
  refine ⟨fun h => ?_,free_mem A P t⟩
  simpa only [Dynamics.cancel] using free_mem A P (-t) h

theorem fourier_mem_iff (x : H) : F x ∈ space A P ↔ x ∈ space A P := by
  let t := (R).velocityScale⁻¹
  have ht : t ≠ 0 := inv_ne_zero (R).velocityScale_pos.ne'
  have hf : (R).flight t = 1 := by
    rw [Particle.flight,show (R).velocityScale * t = 1 from
      mul_inv_cancel₀ (R).velocityScale_pos.ne',inv_one]
  have hp : (R).prefactor 3 t ≠ 0 := by
    have hn := (R).prefactor_norm_sq ht 3
    rw [hf,abs_one,one_pow] at hn
    intro h
    simp [h] at hn
  have he : (U₀).U t ((chirp 3).U (-1) x) =
      (R).prefactor 3 t • (chirp 3).U 1 (F x) := by
    apply Lp.ext
    filter_upwards [(R).fresnel_ae ht ((chirp 3).U (-1) x),
      Lp.coeFn_smul ((R).prefactor 3 t) ((chirp 3).U 1 (F x)),chirp_ae 1 (F x)]
      with q h₁ h₂ h₃
    rw [h₁,h₂,hf,one_smul,Dynamics.cancel',Pi.smul_apply,h₃,smul_eq_mul]
  have hmm := free_mem_iff A P t ((chirp 3).U (-1) x)
  rwa [he,(space A P).smul_mem_iff hp,chirp_mem_iff,chirp_mem_iff] at hmm

theorem inverse_mem_iff (x : H) : (F).symm x ∈ space A P ↔ x ∈ space A P := by
  rw [← fourier_mem_iff A P ((F).symm x),(F).apply_symm_apply]

/-- The incoming Fourier amplitude may be specified directly in terms of
an arbitrary Borel radial function and the harmonic polynomial. -/
theorem radial_frequency_mem {g : ℝ → ℂ} (hg : Measurable g) {x : H}
    (hx : F x =ᵐ[volume] fun ξ => g ‖ξ‖ * (toFun P ξ : ℂ)) : x ∈ space A P :=
  (fourier_mem_iff A P x).mp (radial_mem A P hg hx)

end QM.WaveOperators.Dollard.PartialWave
