module

public import QM.WaveOperators.DollardSpectral
import Mathlib.Tactic.Ring

/-!
# The energy-dependent logarithm in the Coulomb modifier

The convention `log(2E t/ℏ)` changes the asymptotic free amplitude by
a fixed unitary in each time direction. Its multiplier leaves the free
velocity distribution unchanged. The two definitions have identical
interacting scattering ranges.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A

/-- Change of the time unit, as a function of free energy. -/
def offsetSymbol (ξ : Space 3) : ℝ :=
  Real.log (2 * (P).energy ξ / ℏ.val) * symbol A ξ

theorem offsetSymbol_measurable : AEStronglyMeasurable (offsetSymbol A) volume := by
  have he : Measurable (fun ξ : Space 3 => 2 * (P).energy ξ / ℏ.val) :=
    ((measurable_const.mul ((P).energy_continuous 3).measurable).div_const ℏ.val)
  exact (he.log.aestronglyMeasurable.mul (symbol_measurable A))

/-- A fixed unitary change of the free reference amplitude at parameter
`σ = +1` or `−1`. The opposite parameter gives its inverse. -/
def offset : Dynamics H :=
  Dynamics.ofHamiltonian ℏ ((F).symm.unitaryConj (multiplier (offsetSymbol A)))
    (LinearPMap.unitaryConj_isSelfAdjoint
      (multiplier_selfAdjoint (offsetSymbol_measurable A)) _)

theorem offset_ae (r : ℝ) (x : H) :
    F ((offset A).U r x) =ᵐ[volume] fun ξ =>
      phase ℏ r (offsetSymbol A ξ) * F x ξ := by
  have he := Symmetry.Transform.unitaryConj_evolve ℏ (F).symm
    (multiplier_selfAdjoint (offsetSymbol_measurable A)) (F x) r
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  change (F).symm _ = (offset A).U r x at he
  rw [← he, LinearIsometryEquiv.apply_symm_apply]
  exact multiplier_evolve ℏ (offsetSymbol_measurable A) _ _

theorem offset_velocityLaw (r : ℝ) (x : H) :
    (P).velocityLaw ((offset A).U r x) = (P).velocityLaw x := by
  unfold Particle.velocityLaw density
  congr 1
  apply withDensity_congr_ae
  filter_upwards [offset_ae A r x] with ξ hξ
  rw [hξ, norm_mul, norm_phase, one_mul]

theorem offset_phase {ξ : Space 3} (hξ : ξ ≠ 0) {t : ℝ} (ht : 0 < t) :
    phase ℏ (d.time (Real.log t)) (symbol A ξ) * phase ℏ (d.time 1) (offsetSymbol A ξ) =
      phase ℏ (d.time (Real.log (2 * (P).energy ξ * t / ℏ.val))) (symbol A ξ) := by
  have he : 0 < (P).energy ξ := mul_pos (P).scale_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hz : 2 * (P).energy ξ / ℏ.val ≠ 0 :=
    (div_pos (mul_pos zero_lt_two he) ℏ.2).ne'
  rw [show 2 * (P).energy ξ * t / ℏ.val = 2 * (P).energy ξ / ℏ.val * t by ring,
    Real.log_mul hz ht.ne', Direction.time_add, phase, phase, phase, ← Complex.exp_add,
    offsetSymbol]
  congr 1
  cases d <;> simp only [Direction.time] <;> push_cast <;> ring

/-- Free comparison in the energy-dependent convention. -/
def energyReference (t : ℝ) (x : H) : H :=
  reference A d t ((offset A).U (d.time 1) x)

theorem energyReference_frequency {t : ℝ} (ht : 0 < t) (x : H) :
    F (energyReference A d t x) =ᵐ[volume] fun ξ =>
      phase ℏ (d.time t) ((P).energy ξ) *
        (phase ℏ (d.time (Real.log (2 * (P).energy ξ * t / ℏ.val))) (symbol A ξ) * F x ξ) := by
  refine (reference_frequency A d t _).trans ?_
  filter_upwards [offset_ae A (d.time 1) x, ae_nonzero] with ξ hξ h₀
  rw [hξ, ← mul_assoc _ (phase ℏ (d.time 1) _), offset_phase A d h₀ ht]

/-- The wave isometry in this phase convention. -/
def energyWave : H →ₗᵢ[ℂ] H where
  toFun x := wave A d ((offset A).U (d.time 1) x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smul, map_smul]; rfl
  norm_map' x := by
    change ‖wave A d ((offset A).U (d.time 1) x)‖ = ‖x‖
    rw [norm_wave, Dynamics.norm]

theorem energy_converges (x : H) :
    Tendsto (fun t => Coulomb.propagator A (-(d.time t)) (energyReference A d t x))
      atTop (𝓝 (energyWave A d x)) :=
  converges A d ((offset A).U (d.time 1) x)

theorem energyWave_range : (energyWave A d).toLinearMap.range = scatteringSpace A d := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(offset A).U (d.time 1) x, rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(offset A).U (-(d.time 1)) x, ?_⟩
    change wave A d ((offset A).U (d.time 1) ((offset A).U (-(d.time 1)) x)) = wave A d x
    rw [Dynamics.cancel']

end QM.WaveOperators.Dollard
