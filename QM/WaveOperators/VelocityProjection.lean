module

public import QM.WaveOperators.Velocity
public import QM.WaveOperators.EnergyLaw

/-!
# Strong asymptotic velocity projections

A moving position projection, evolved back to the preparation time,
converges strongly on scattering states to the corresponding free velocity
projection transported by the wave operator. Energy selections are exactly
the events obtained from `v ↦ m‖v‖²/2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace Set
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Particle

variable (P : Particle) {n : ℕ} {E : Set (Space n)}

/-- Pulling back the frequency detector through the free Fourier unitary. -/
def velocityProjection (hE : MeasurableSet E) :
    SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  (fourierUnitary n).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((detector (hE.preimage (P.velocity_measurable n))).comp
      (fourierUnitary n).toLinearIsometry.toContinuousLinearMap)

theorem fourier_velocityProjection (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    fourierUnitary n (P.velocityProjection hE x) =
      detector (hE.preimage (P.velocity_measurable n)) (fourierUnitary n x) :=
  (fourierUnitary n).apply_symm_apply _

theorem velocityProjection_weight (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    ‖P.velocityProjection hE x‖ ^ 2 = (P.velocityLaw x).real E := by
  rw [← (fourierUnitary n).norm_map, P.fourier_velocityProjection hE,
    detector_weight, P.velocityLaw_real hE]

theorem velocityProjection_projection (hE : MeasurableSet E) :
    IsStarProjection (P.velocityProjection hE) := by
  let hD := hE.preimage (P.velocity_measurable n)
  constructor
  · change P.velocityProjection hE * P.velocityProjection hE = P.velocityProjection hE
    apply ContinuousLinearMap.ext
    intro x
    change P.velocityProjection hE (P.velocityProjection hE x) = P.velocityProjection hE x
    apply (fourierUnitary n).injective
    rw [P.fourier_velocityProjection, P.fourier_velocityProjection,
      Projective.project_twice (detector_projection hD)]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hd := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (detector_projection hD).isSelfAdjoint
    change ⟪P.velocityProjection hE x, y⟫_ℂ = ⟪x, P.velocityProjection hE y⟫_ℂ
    rw [← (fourierUnitary n).inner_map_map, ← (fourierUnitary n).inner_map_map x,
      P.fourier_velocityProjection, P.fourier_velocityProjection]
    exact hd _ _

private theorem screen_approx {s : ℝ} (hs : s ≠ 0) (u x : SpaceDHilbertSpace n) :
    ‖u - P.screen n hs (fourierUnitary n x)‖ ≤
      ‖u - (P.reference n).U s x‖ + ‖(chirp n).U (P.flight s) x - x‖ := by
  rw [← P.screen_distance hs]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Comparison of post-measurement vectors before normalization. -/
theorem flight_projection_error {s : ℝ} (hs : s ≠ 0) (hE : MeasurableSet E)
    (u v x : SpaceDHilbertSpace n) :
    ‖detector (measurable_flightEvent s hE) u - v‖ ≤
      (‖u - (P.reference n).U s x‖ + ‖(chirp n).U (P.flight s) x - x‖) +
      (‖v - (P.reference n).U s (P.velocityProjection hE x)‖ +
        ‖(chirp n).U (P.flight s) (P.velocityProjection hE x) - P.velocityProjection hE x‖) := by
  let D := detector (measurable_flightEvent s hE)
  let y := P.screen n hs (fourierUnitary n x)
  refine (norm_sub_le_norm_sub_add_norm_sub (D u) (D y) v).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact (detector_le _ _).trans (P.screen_approx hs u x)
  · rw [norm_sub_rev]
    have he : D y = P.screen n hs (fourierUnitary n (P.velocityProjection hE x)) := by
      rw [P.fourier_velocityProjection]
      exact P.screen_detector hs hE _
    rw [he]
    exact P.screen_approx hs v _

/-- Identification of the asymptotic state of the moving-detector branch. -/
theorem flight_projection_limit (d : Direction) (hE : MeasurableSet E)
    (x : SpaceDHilbertSpace n) {u v : ℝ → SpaceDHilbertSpace n}
    (hu : Tendsto (fun t => ‖u t - (P.reference n).U (d.time t) x‖) atTop (𝓝 0))
    (hv : Tendsto (fun t => ‖v t - (P.reference n).U (d.time t) (P.velocityProjection hE x)‖)
      atTop (𝓝 0)) :
    Tendsto (fun t => ‖detector (measurable_flightEvent (d.time t) hE) (u t) - v t‖)
      atTop (𝓝 0) := by
  have hc (y : SpaceDHilbertSpace n) :
      Tendsto (fun t => ‖(chirp n).U (P.flight (d.time t)) y - y‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (P.chirp_tendsto d y)
  have ht := (hu.add (hc x)).add (hv.add (hc (P.velocityProjection hE x)))
  simp only [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with t ht₀
  exact P.flight_projection_error (d.time_ne ht₀) hE _ _ x

/-- A signed-time position detector in the Heisenberg picture. -/
def heisenbergFlight (D : Dynamics (SpaceDHilbertSpace n)) (s : ℝ) (hE : MeasurableSet E) :
    SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n :=
  (D.U (-s)).comp ((detector (measurable_flightEvent s hE)).comp (D.U s))

theorem heisenbergFlight_apply (D : Dynamics (SpaceDHilbertSpace n)) (s : ℝ)
    (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    heisenbergFlight D s hE x =
      D.U (-s) (detector (measurable_flightEvent s hE) (D.U s x)) := rfl

theorem heisenbergFlight_projection (D : Dynamics (SpaceDHilbertSpace n)) (s : ℝ)
    (hE : MeasurableSet E) : IsStarProjection (heisenbergFlight D s hE) := by
  have hd := detector_projection (measurable_flightEvent s hE)
  constructor
  · change heisenbergFlight D s hE * heisenbergFlight D s hE = heisenbergFlight D s hE
    apply ContinuousLinearMap.ext
    intro x
    change heisenbergFlight D s hE (heisenbergFlight D s hE x) = heisenbergFlight D s hE x
    rw [heisenbergFlight_apply, heisenbergFlight_apply, Dynamics.cancel',
      Projective.project_twice hd]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪heisenbergFlight D s hE x, y⟫_ℂ = ⟪x, heisenbergFlight D s hE y⟫_ℂ
    rw [← D.inner s, ← D.inner s x, heisenbergFlight_apply, heisenbergFlight_apply,
      Dynamics.cancel', Dynamics.cancel']
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hd.isSelfAdjoint _ _

theorem heisenbergFlight_weight (D : Dynamics (SpaceDHilbertSpace n)) (s : ℝ)
    (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    Projective.weight (heisenbergFlight D s hE) x = (density (D.U s x)).real (flightEvent s E) := by
  rw [Projective.weight, heisenbergFlight_apply, Dynamics.norm, detector_weight]

private theorem heisenberg_limit (D : Dynamics (SpaceDHilbertSpace n)) (d : Direction)
    (hE : MeasurableSet E) (x y z : SpaceDHilbertSpace n)
    (hy : Tendsto (fun t => ‖D.U (d.time t) y - (P.reference n).U (d.time t) x‖)
      atTop (𝓝 0))
    (hz : Tendsto (fun t => ‖D.U (d.time t) z -
      (P.reference n).U (d.time t) (P.velocityProjection hE x)‖) atTop (𝓝 0)) :
    Tendsto (fun t => heisenbergFlight D (d.time t) hE y) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine (P.flight_projection_limit d hE x hy hz).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [heisenbergFlight_apply, ← D.dist_map (d.time t), Dynamics.cancel', dist_eq_norm]

/-- Strong convergence of the free Heisenberg projections. -/
theorem free_velocity_strong (d : Direction) (hE : MeasurableSet E) (x : SpaceDHilbertSpace n) :
    Tendsto (fun t => heisenbergFlight (P.reference n) (d.time t) hE x)
      atTop (𝓝 (P.velocityProjection hE x)) :=
  P.heisenberg_limit (P.reference n) d hE x _ _ (by simp) (by simp)

variable (V : Potential) (d : Direction)

/-- Strong convergence on the wave range. -/
theorem wave_velocity_strong {E : Set (Space 3)} (hE : MeasurableSet E) (x : SpaceDHilbertSpace 3) :
    Tendsto (fun t => heisenbergFlight (P.interacting V) (d.time t) hE ((P.wave V d).W x))
      atTop (𝓝 ((P.wave V d).W (P.velocityProjection hE x))) :=
  P.heisenberg_limit (P.interacting V) d hE x _ _
    (P.wave_asymptotic V d x) (P.wave_asymptotic V d _)

/-- The finite-time branch has positive weight eventually whenever the
limiting event has positive mass. -/
theorem wave_velocity_possible {E : Set (Space 3)} (hE : MeasurableSet E)
    (x : SpaceDHilbertSpace 3) (hp : 0 < (P.velocityLaw x).real E) :
    ∀ᶠ t in atTop, 0 < Projective.weight (heisenbergFlight (P.interacting V) (d.time t) hE)
      ((P.wave V d).W x) := by
  simp only [heisenbergFlight_weight]
  exact (P.wave_flight V d x hE).eventually (lt_mem_nhds hp)

/-- Normalized post-selection by the time-of-flight detector also converges.
The inverse norm at an impossible finite-time outcome is harmless because
`wave_velocity_possible` excludes such outcomes on a tail. -/
theorem wave_velocity_select {E : Set (Space 3)} (hE : MeasurableSet E)
    (x : SpaceDHilbertSpace 3) (hp : 0 < (P.velocityLaw x).real E) :
    Tendsto (fun t =>
      let y := heisenbergFlight (P.interacting V) (d.time t) hE ((P.wave V d).W x)
      ‖y‖⁻¹ • y)
      atTop (𝓝 ((P.wave V d).W (Projective.select (P.velocityProjection hE) x
        (by rw [Projective.weight, P.velocityProjection_weight]; exact hp)))) := by
  have ht := P.wave_velocity_strong V d hE x
  have hn : ‖(P.wave V d).W (P.velocityProjection hE x)‖ ≠ 0 := by
    rw [LinearIsometry.norm_map]
    intro h
    rw [← P.velocityProjection_weight hE, h, zero_pow (by decide : 2 ≠ 0)] at hp
    exact lt_irrefl _ hp
  have he := (ht.norm.inv₀ hn).smul ht
  rw [LinearIsometry.norm_map] at he
  have hs (c : ℝ) (z : SpaceDHilbertSpace 3) :
      (P.wave V d).W (c • z) = c • (P.wave V d).W z :=
    (P.wave V d).W.toContinuousLinearMap.map_smul_of_tower c z
  unfold Projective.select
  erw [hs]
  exact he

/-- The kinetic energy expressed in velocity coordinates. -/
def kinetic (v : Space n) : ℝ := P.mass * ‖v‖ ^ 2 / 2

theorem kinetic_measurable (n : ℕ) : Measurable (P.kinetic (n := n)) := by
  unfold kinetic
  fun_prop

theorem kinetic_velocity (ξ : Space n) : P.kinetic (P.velocity ξ) = P.energy ξ := by
  have hm := P.mass_pos
  rw [kinetic, velocity, norm_smul, Real.norm_of_nonneg P.velocityScale_pos.le,
    P.velocityScale_eq, energy, scale]
  field_simp

theorem energy_from_velocity (x : SpaceDHilbertSpace n) :
    (P.velocityLaw x).map P.kinetic =
      (Spectral.resolution (P.free n) (P.free_selfAdjoint n)).diagonalMeasure x := by
  rw [velocityLaw, Measure.map_map (P.kinetic_measurable n) (P.velocity_measurable n),
    P.energy_map, show P.kinetic ∘ P.velocity = P.energy (n := n) from
      funext (fun ξ => P.kinetic_velocity ξ)]

theorem wave_energy_from_velocity (x : SpaceDHilbertSpace 3) :
    (P.velocityLaw x).map P.kinetic =
      (Spectral.resolution (P.total V) (P.total_selfAdjoint V)).diagonalMeasure
        ((P.wave V d).W x) := by
  rw [P.energy_from_velocity, (P.wave V d).diagonalMeasure]

private theorem projection_ext {A B : SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n}
    (ha : IsStarProjection A) (hb : IsStarProjection B)
    (he : ∀ x, Projective.weight A x = Projective.weight B x) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have hz : A (x - B x) = 0 := by
    rw [← Projective.weight_zero_iff, he, Projective.weight_zero_iff,
      map_sub, Projective.project_twice hb, sub_self]
  have ho := Projective.weight_add_complement ha (B x)
  have hbb : Projective.weight B (B x) = ‖B x‖ ^ 2 := by
    rw [Projective.weight, Projective.project_twice hb]
  rw [he, hbb, add_eq_left, Projective.weight_zero_iff] at ho
  change B x - A (B x) = 0 at ho
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans (sub_eq_zero.mp ho).symm

open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics in
theorem velocityProjection_energy (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P.velocityProjection (hB.preimage (P.kinetic_measurable n)) =
      Spectral.event (P.free n) (P.free_selfAdjoint n) B := by
  apply projection_ext (P.velocityProjection_projection _) (Spectral.event_projection _ _ _)
  intro x
  have hm := congrArg (fun μ : Measure ℝ => (μ B).toReal) (P.energy_from_velocity x)
  simp only [Measure.map_apply (P.kinetic_measurable n) hB,
    WOTSpectralMeasure.diagonalMeasure_apply_eq_norm_sq _ _ _ hB,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hm
  rw [Projective.weight, P.velocityProjection_weight]
  exact hm

/-- A late or early flight-energy measurement implements the **interacting**
spectral projection on scattering states, including branches of weight zero. -/
theorem flight_energy_strong {B : Set ℝ} (hB : MeasurableSet B) (x : SpaceDHilbertSpace 3) :
    Tendsto (fun t => heisenbergFlight (P.interacting V) (d.time t)
      (hB.preimage (P.kinetic_measurable 3)) ((P.wave V d).W x)) atTop
      (𝓝 (Spectral.event (P.total V) (P.total_selfAdjoint V) B ((P.wave V d).W x))) := by
  rw [(P.wave V d).event hB, ← P.velocityProjection_energy 3 hB]
  exact P.wave_velocity_strong V d _ x

end QM.WaveOperators.Particle
