module

public import QM.WaveOperators.DollardPhaseShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coulomb comparison with `log(cEt/ℏ)`

The choice `c=4` is the stationary convention `log(2ρr)` on the free
ray. Changing this reference phase leaves each wave range, the free
velocity law and the unitarity of the scattering map intact.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (c : ℝ) (d : Direction)
local notation "P" => particle A
local notation "K" => Particle.free (particle A) 3
local notation "hK" => Particle.free_selfAdjoint (particle A) 3

def scaleSymbol (ξ : Space 3) : ℝ :=
  Real.log (c * (P).energy ξ / ℏ.val) * symbol A ξ

theorem scaleSymbol_measurable : AEStronglyMeasurable (scaleSymbol A c) volume := by
  have he : Measurable (fun ξ : Space 3 => c * (P).energy ξ / ℏ.val) :=
    (measurable_const.mul ((P).energy_continuous 3).measurable).div_const ℏ.val
  exact he.log.aestronglyMeasurable.mul (symbol_measurable A)

def scaleShift : Dynamics H :=
  Dynamics.ofHamiltonian ℏ ((F).symm.unitaryConj (multiplier (scaleSymbol A c)))
    (LinearPMap.unitaryConj_isSelfAdjoint
      (multiplier_selfAdjoint (scaleSymbol_measurable A c)) _)

theorem scaleShift_ae (r : ℝ) (x : H) :
    F ((scaleShift A c).U r x) =ᵐ[volume] fun ξ =>
      phase ℏ r (scaleSymbol A c ξ) * F x ξ := by
  have he := Symmetry.Transform.unitaryConj_evolve ℏ (F).symm
    (multiplier_selfAdjoint (scaleSymbol_measurable A c)) (F x) r
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  change (F).symm _ = (scaleShift A c).U r x at he
  rw [← he, LinearIsometryEquiv.apply_symm_apply]
  exact multiplier_evolve ℏ (scaleSymbol_measurable A c) _ _

theorem scaleShift_velocityLaw (r : ℝ) (x : H) :
    (P).velocityLaw ((scaleShift A c).U r x) = (P).velocityLaw x := by
  unfold Particle.velocityLaw density
  congr 1
  apply withDensity_congr_ae
  filter_upwards [scaleShift_ae A c r x] with ξ hξ
  rw [hξ,norm_mul,norm_phase,one_mul]

def energyShift (r e : ℝ) : ℂ :=
  Laplace.oscillate (-r * Real.log (c * e / ℏ.val) * sommerfeld A (numberOfEnergy A e))

theorem energyShift_measurable (r : ℝ) : Measurable (energyShift A c r) := by
  have he : Measurable (numberOfEnergy A) := by unfold numberOfEnergy; fun_prop
  have hs := sommerfeld_measurable A
  unfold energyShift Laplace.oscillate
  fun_prop

theorem energyShift_eq (r : ℝ) (ξ : Space 3) :
    energyShift A c r ((P).energy ξ) = phase ℏ r (scaleSymbol A c ξ) := by
  rw [energyShift,numberOfEnergy_eq,← symbol_waveNumber,Laplace.oscillate,phase,scaleSymbol]
  congr 3
  ring

def scaleMultiplier (r : ℝ) : Channel.BorelMultiplier :=
  ⟨energyShift A c r,energyShift_measurable A c r,1,fun _ => (Laplace.oscillate_norm _).le⟩

theorem scaleShift_function (r : ℝ) (x : H) :
    (scaleShift A c).U r x = (scaleMultiplier A c r).operator K hK x := by
  apply (F).injective
  apply Lp.ext
  filter_upwards [scaleShift_ae A c r x,
    (P).fourier_multiplier_ae (scaleMultiplier A c r) x] with ξ h₁ h₂
  rw [h₁,h₂,← energyShift_eq]
  rfl

theorem PartialWave.scaleShift_mem {l : ℕ} (Q : harmonicSubmodule 3 l)
    (r : ℝ) {x : H} (hx : x ∈ space A Q) : (scaleShift A c).U r x ∈ space A Q := by
  rw [scaleShift_function]
  exact Channel.boundedFunction_mem K hK (anchor_free A) (closed A Q)
    (free_invariant A Q) _ _ hx

def scaledReference (t : ℝ) (x : H) : H :=
  reference A d t ((scaleShift A c).U (d.time 1) x)

theorem scaled_phase (hc : 0 < c) {ξ : Space 3} (hξ : ξ ≠ 0) {t : ℝ} (ht : 0 < t) :
    phase ℏ (d.time (Real.log t)) (symbol A ξ) * phase ℏ (d.time 1) (scaleSymbol A c ξ) =
      phase ℏ (d.time (Real.log (c * (P).energy ξ * t / ℏ.val))) (symbol A ξ) := by
  have he : 0 < (P).energy ξ := mul_pos (P).scale_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hz := (div_pos (mul_pos hc he) ℏ.2).ne'
  rw [show c * (P).energy ξ * t / ℏ.val = c * (P).energy ξ / ℏ.val * t by ring,
    Real.log_mul hz ht.ne',Direction.time_add,phase,phase,phase,← Complex.exp_add,scaleSymbol]
  congr 1
  cases d <;> simp only [Direction.time] <;> push_cast <;> ring

theorem scaledReference_frequency (hc : 0 < c) {t : ℝ} (ht : 0 < t) (x : H) :
    F (scaledReference A c d t x) =ᵐ[volume] fun ξ =>
      phase ℏ (d.time t) ((P).energy ξ) *
        (phase ℏ (d.time (Real.log (c * (P).energy ξ * t / ℏ.val))) (symbol A ξ) * F x ξ) := by
  refine (reference_frequency A d t _).trans ?_
  filter_upwards [scaleShift_ae A c (d.time 1) x,ae_nonzero] with ξ hξ h₀
  rw [hξ,← mul_assoc _ (phase ℏ (d.time 1) _),scaled_phase A c d hc h₀ ht]

def scaledWave : H →ₗᵢ[ℂ] H where
  toFun x := wave A d ((scaleShift A c).U (d.time 1) x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' r x := by rw [map_smul,map_smul]; rfl
  norm_map' x := by
    change ‖wave A d ((scaleShift A c).U (d.time 1) x)‖ = ‖x‖
    rw [norm_wave,Dynamics.norm]

theorem scaledWave_converges (x : H) :
    Tendsto (fun t => Coulomb.propagator A (-(d.time t)) (scaledReference A c d t x))
      atTop (𝓝 (scaledWave A c d x)) :=
  converges A d ((scaleShift A c).U (d.time 1) x)

theorem scaledWave_range : (scaledWave A c d).toLinearMap.range = scatteringSpace A d := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(scaleShift A c).U (-(d.time 1)) x, ?_⟩
    change wave A d ((scaleShift A c).U (d.time 1) ((scaleShift A c).U (-(d.time 1)) x)) =
      wave A d x
    rw [Dynamics.cancel']

theorem scaledWave_flight (x : H) {B : Set (Space 3)} (hB : MeasurableSet B) :
    Tendsto (fun t => (density (Coulomb.propagator A (d.time t) (scaledWave A c d x))).real
      (flightEvent (d.time t) B)) atTop (𝓝 (((P).velocityLaw x).real B)) := by
  have h := flight A d ((scaleShift A c).U (d.time 1) x) hB
  rw [scaleShift_velocityLaw] at h
  exact h

def scaledS : H →L[ℂ] H :=
  (scaledWave A c .outgoing).toContinuousLinearMap.adjoint.comp
    (scaledWave A c .incoming).toContinuousLinearMap

theorem scaledS_apply (x : H) :
    scaledS A c x = (scaleShift A c).U (-1) (S A ((scaleShift A c).U (-1) x)) := by
  apply ext_inner_right ℂ
  intro y
  change ⟪(scaledWave A c .outgoing).toContinuousLinearMap.adjoint
    (scaledWave A c .incoming x),y⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left,← (scaleShift A c).inner 1 ((scaleShift A c).U (-1) _),
    Dynamics.cancel',S_apply,back_inner]
  rfl

theorem scaledS_unitary : scaledS A c ∈ unitary (H →L[ℂ] H) := by
  have he : scaledS A c = (scaleShift A c).U (-1) * S A * (scaleShift A c).U (-1) := by
    apply ContinuousLinearMap.ext
    exact scaledS_apply A c
  rw [he]
  exact (unitary _).mul_mem ((unitary _).mul_mem ((scaleShift A c).group.unitary _)
    (S_unitary A)) ((scaleShift A c).group.unitary _)

theorem scaledS_reconstruct (x : H) :
    scaledWave A c .outgoing (scaledS A c x) = scaledWave A c .incoming x := by
  change wave A .outgoing ((scaleShift A c).U 1 (scaledS A c x)) =
    wave A .incoming ((scaleShift A c).U (-1) x)
  rw [scaledS_apply,Dynamics.cancel',S_reconstruct]

theorem scaledS_two : scaledS A 2 = energyS A := rfl

/-- The comparison reference with the stationary logarithm `log(4Et/ℏ)`. -/
abbrev stationaryReference := scaledReference A 4

abbrev stationaryWave := scaledWave A 4

/-- Scattering operator defined by the two time-dependent wave operators
in the stationary logarithm convention. -/
abbrev stationaryS := scaledS A 4

end QM.WaveOperators.Dollard
