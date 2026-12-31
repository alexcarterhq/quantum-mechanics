module

public import QM.WaveOperators.Multiplier
public import QM.WaveOperators.Spectral
public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Fourier

/-!
# Free evolution on Euclidean space

In cyclic frequencies `ξ` the momentum is `2πℏξ`. The kinetic operator
has its maximal domain in that representation. We also connect the
inverse Plancherel unitary to the ordinary inverse Fourier integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Real
open scoped FourierTransform SchwartzMap ContDiff

namespace QM.WaveOperators

variable {n : ℕ}

private theorem test_ext {u : SpaceDHilbertSpace n} {v : Space n → ℂ}
    (hc : Continuous v) (hp : ∀ f : 𝓢(Space n, ℂ),
      Lp.toTemperedDistribution u f = ∫ x, f x • v x) :
    ⇑u =ᵐ[volume] v := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro f hf hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ f) := hs.comp_left rfl
  have hf' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := by fun_prop
  simpa using hp (hs'.toSchwartzMap hf')

/-- The inverse unitary agrees a.e. with the continuous integral transform
when the frequency representative is also in `L¹`. -/
theorem inverse_ae {f : Space n → ℂ} (hf : Integrable f)
    (u : SpaceDHilbertSpace n) (hu : u =ᵐ[volume] f) :
    (fourierUnitary n).symm u =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner.neg hf
  refine test_ext hc fun g => ?_
  rw [fourierUnitary_symm_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
    TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x, 𝓕⁻ g x • f x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    _ = _ := by
      have hflip : (-innerₗ (Space n)).flip = -innerₗ (Space n) := by
        change -(innerₗ (Space n)).flip = -innerₗ (Space n)
        rw [flip_innerₗ]
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (Space n))
        (μ := volume) (ν := volume) continuous_fourierChar continuous_inner.neg g.integrable hf
      rw [hflip] at h
      simpa only [SchwartzMap.fourierInv_coe] using! h

theorem inverse_norm_le (f : Space n → ℂ) (x : Space n) :
    ‖𝓕⁻ f x‖ ≤ ∫ ξ, ‖f ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm fourierChar volume
    (-innerₗ (Space n)) f x

/-- Physical parameters, kept symbolic throughout. -/
structure Particle where
  h : Hbar
  mass : ℝ
  mass_pos : 0 < mass

namespace Particle

variable (P : Particle)

/-- The kinetic coefficient in cyclic frequency. -/
def scale : ℝ := (2 * π * P.h.val) ^ 2 / (2 * P.mass)

theorem scale_pos : 0 < P.scale := by
  have hm := P.mass_pos
  have hh := P.h.2
  unfold scale
  positivity

def energy (ξ : Space n) : ℝ := P.scale * ‖ξ‖ ^ 2

theorem energy_nonneg (ξ : Space n) : 0 ≤ P.energy ξ :=
  mul_nonneg P.scale_pos.le (sq_nonneg _)

theorem energy_continuous (n : ℕ) : Continuous (P.energy (n := n)) := by
  unfold energy
  fun_prop

/-- The free Hamiltonian in position space. -/
def free (n : ℕ) : SpaceDHilbertSpace n →ₗ.[ℂ] SpaceDHilbertSpace n :=
  (fourierUnitary n).symm.unitaryConj (multiplier P.energy)

theorem free_selfAdjoint (n : ℕ) : IsSelfAdjoint (P.free n) :=
  LinearPMap.unitaryConj_isSelfAdjoint
    (multiplier_selfAdjoint (P.energy_continuous n).aestronglyMeasurable) _

theorem mem_free (u : SpaceDHilbertSpace n) :
    u ∈ (P.free n).domain ↔
    MemLp (fun ξ => (P.energy ξ : ℂ) * fourierUnitary n u ξ) 2 volume := Iff.rfl

theorem fourier_free (u : (P.free n).domain) :
    fourierUnitary n (P.free n u) =ᵐ[volume]
      fun ξ => (P.energy ξ : ℂ) * fourierUnitary n (u : SpaceDHilbertSpace n) ξ := by
  change fourierUnitary n ((fourierUnitary n).symm
    (multiplier P.energy ⟨fourierUnitary n (u : SpaceDHilbertSpace n), u.2⟩)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact multiplier_apply _

/-- Physical free dynamics, defined by the self-adjoint Hamiltonian. -/
abbrev reference (n : ℕ) : Dynamics (SpaceDHilbertSpace n) :=
  Dynamics.ofHamiltonian P.h (P.free n) (P.free_selfAdjoint n)

theorem free_frequency (t : ℝ) (u : SpaceDHilbertSpace n) :
    fourierUnitary n ((P.reference n).U t u) =ᵐ[volume]
      fun ξ => phase P.h t (P.energy ξ) * fourierUnitary n u ξ := by
  have he := Symmetry.Transform.unitaryConj_evolve P.h (fourierUnitary n).symm
    (multiplier_selfAdjoint (P.energy_continuous n).aestronglyMeasurable)
    (fourierUnitary n u) t
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  change fourierUnitary n (Spectral.evolve (P.free n) (P.free_selfAdjoint n) P.h t u)
    =ᵐ[volume] _
  change (fourierUnitary n).symm _ =
    Spectral.evolve (P.free n) (P.free_selfAdjoint n) P.h t u at he
  rw [← he, LinearIsometryEquiv.apply_symm_apply]
  exact multiplier_evolve P.h (P.energy_continuous n).aestronglyMeasurable _ _

theorem free_integral (t : ℝ) (u : SpaceDHilbertSpace n)
    {f : Space n → ℂ} (hf : Integrable f) (hu : fourierUnitary n u =ᵐ[volume] f) :
    (P.reference n).U t u =ᵐ[volume] 𝓕⁻ (fun ξ => phase P.h t (P.energy ξ) * f ξ) := by
  have hc : Continuous (fun ξ : Space n => phase P.h t (P.energy ξ)) := by
    unfold phase energy
    fun_prop
  have hi : Integrable (fun ξ => phase P.h t (P.energy ξ) * f ξ) :=
    hf.mono (hc.aestronglyMeasurable.mul hf.1) (Eventually.of_forall fun _ => by simp)
  have hv : fourierUnitary n ((P.reference n).U t u) =ᵐ[volume]
      fun ξ => phase P.h t (P.energy ξ) * f ξ := by
    filter_upwards [P.free_frequency t u, hu] with ξ h₁ h₂
    rw [h₁, h₂]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using inverse_ae hi _ hv

end Particle
end QM.WaveOperators
