module

public import QM.WaveOperators.AngularDecomposition

/-!
# The scattering operator on unrestricted angular packets

With the stationary logarithm convention the outgoing Fourier transform
is the orthogonal sum of the Gamma phases times the incoming components.
The expansion is an identity in Hilbert space. For a finite superposition
it also gives an explicit almost-everywhere representative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Real
open PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

namespace QM.WaveOperators.Dollard.Angular

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
local notation "Fₗ" => LinearIsometry.toContinuousLinearMap
  (LinearIsometryEquiv.toLinearIsometry (fourierUnitary 3))
variable (A : HydrogenAtom 3) {l : ℕ}

theorem invariant (l : ℕ) (T : H →L[ℂ] H)
    (h : ∀ Q : harmonicSubmodule 3 l, ∀ x ∈ PartialWave.space A Q, T x ∈ PartialWave.space A Q)
    {x : H} (hx : x ∈ sector A l) : T x ∈ sector A l := by
  let L := (sector A l).comap T.toLinearMap
  have hc : IsClosed (L : Set H) := (closed A l).preimage T.continuous
  exact sector_le A l hc (fun Q y hy => space_le A Q (h Q y hy)) hx

theorem component_map (T : H →L[ℂ] H)
    (h : ∀ l : ℕ, ∀ x ∈ sector A l, T x ∈ sector A l) (l : ℕ) (x : H) :
    component A l (T x) = T (component A l x) :=
  component_unique A ((expansion A x).mapL T) (fun m => h m _ (component_mem A m x)) l

theorem fourier_mem {x : H} (hx : x ∈ sector A l) : F x ∈ sector A l :=
  invariant A l Fₗ (fun Q y => (PartialWave.fourier_mem_iff A Q y).mpr) hx

theorem inverse_mem {x : H} (hx : x ∈ sector A l) : (F).symm x ∈ sector A l :=
  invariant A l (F).symm.toLinearIsometry.toContinuousLinearMap
    (fun Q y => (PartialWave.inverse_mem_iff A Q y).mpr) hx

theorem component_fourier (l : ℕ) (x : H) :
    component A l (F x) = F (component A l x) :=
  component_map A Fₗ (fun _ _ => fourier_mem A) l x

theorem stationaryS_mem {x : H} (hx : x ∈ sector A l) : stationaryS A x ∈ sector A l := by
  apply invariant A l (stationaryS A) _ hx
  intro Q y hy
  rw [stationaryS,scaledS_apply]
  exact PartialWave.scaleShift_mem A 4 Q (-1) (PartialWave.S_mem A Q
    (PartialWave.scaleShift_mem A 4 Q (-1) hy))

theorem component_stationaryS (l : ℕ) (x : H) :
    component A l (stationaryS A x) = stationaryS A (component A l x) :=
  component_map A (stationaryS A) (fun _ _ => stationaryS_mem A) l x

theorem stationaryS_norm (x : H) : ‖stationaryS A x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (stationaryS_unitary A) x

theorem angular_probability (l : ℕ) (x : H) :
    ‖component A l (stationaryS A x)‖ ^ 2 = ‖component A l x‖ ^ 2 := by
  rw [component_stationaryS,stationaryS_norm]

/-- Radial multiplier on the Fourier side for one whole angular sector. -/
def factor (l : ℕ) : Channel.BorelMultiplier :=
  ⟨fun r => Rutherford.partialS (sommerfeld A (2 * π * r)) l,
    (stationary_continuous l).measurable.comp ((sommerfeld_measurable A).comp
      (show Measurable (fun r : ℝ => 2 * π * r) by fun_prop)),
    1,fun _ => (Rutherford.partialS_norm _ _).le⟩

theorem stationaryS_sector {x : H} (hx : x ∈ sector A l) :
    F (stationaryS A x) = Radial.op (factor A l) (F x) := by
  let T := (Fₗ).comp (stationaryS A) - (Radial.op (factor A l)).comp Fₗ
  have h : sector A l ≤ T.ker := by
    apply sector_le A l T.isClosed_ker
    intro Q y hy
    exact sub_eq_zero.mpr (Lp.ext ((PartialWave.stationaryS_fourier A Q hy).trans
      (Radial.op_ae (factor A l) (F y)).symm))
  exact sub_eq_zero.mp (h hx)

theorem stationaryS_fourier {x : H} (hx : x ∈ sector A l) :
    F (stationaryS A x) =ᵐ[volume] fun ξ =>
      Rutherford.partialS (sommerfeld A (waveNumber ξ)) l * F x ξ := by
  rw [stationaryS_sector A hx]
  exact Radial.op_ae _ _

/-- The exact outgoing momentum expansion of an arbitrary incoming packet. -/
theorem scattered_expansion (x : H) :
    HasSum (fun l => Radial.op (factor A l) (component A l (F x)))
      (F (stationaryS A x)) := by
  have h := expansion A (F (stationaryS A x))
  simp_rw [component_fourier,component_stationaryS,stationaryS_sector A (component_mem A _ _)] at h
  simpa only [component_fourier] using h

theorem finite_packet {ι : Type*} (s : Finset ι) (degree : ι → ℕ) (x : ι → H)
    (hx : ∀ i ∈ s, x i ∈ sector A (degree i)) :
    F (stationaryS A (∑ i ∈ s, x i)) =ᵐ[volume] fun ξ =>
      ∑ i ∈ s, Rutherford.partialS (sommerfeld A (waveNumber ξ)) (degree i) * F (x i) ξ := by
  rw [map_sum,map_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum fun i hi =>
    stationaryS_fourier A (hx i hi)).trans ?_)
  exact Eventually.of_forall fun ξ => Finset.sum_apply ξ s _

end QM.WaveOperators.Dollard.Angular
