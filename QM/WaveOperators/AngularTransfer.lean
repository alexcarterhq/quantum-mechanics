module

public import QM.WaveOperators.AngleTranslation

/-!
# Strict transfer into an initially empty angular sector

For a unitary scattering operator a change in angular statistics implies
a positive transition from one side of an angular threshold to the other.
An early position detector is reflected through the origin because
physical time is negative on the incoming side.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ENNReal

namespace QM.WaveOperators

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S Q : H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem normalize_transition (x : H) (hx : Q x = 0) (hs : Q (S x) ≠ 0) :
    ∃ y : H, ‖y‖ = 1 ∧ Q y = 0 ∧ Q (S y) ≠ 0 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => by simp [h] at hs)
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  · rw [Q.map_smul_of_tower, hx, smul_zero]
  · rw [S.map_smul_of_tower, Q.map_smul_of_tower]
    exact smul_ne_zero (inv_ne_zero hn) hs

/-- A changed marginal entails a positive transition between complementary
subspaces. No finite-dimensional hypothesis is used. -/
theorem projection_transfer (hs : S ∈ unitary (H →L[ℂ] H)) (hq : IsStarProjection Q)
    {x : H} (h : ‖Q (S x)‖ ^ 2 ≠ ‖Q x‖ ^ 2) :
    (∃ y : H, ‖y‖ = 1 ∧ Q y = 0 ∧ Q (S y) ≠ 0) ∨
      (∃ y : H, ‖y‖ = 1 ∧ (1 - Q) y = 0 ∧ (1 - Q) (S y) ≠ 0) := by
  by_cases h₀ : Q (S (x - Q x)) = 0
  · right
    refine normalize_transition (S := S) (Q x) ?_ ?_
    · rw [sub_apply, one_apply_eq_self, Projective.project_twice hq, sub_self]
    · intro h₁
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h₁
      rw [map_sub, map_sub, sub_eq_zero] at h₀
      apply h
      rw [h₀, ← h₁, ContinuousLinearMap.norm_map_of_mem_unitary hs]
  · left
    exact normalize_transition (x - Q x)
      (by rw [map_sub, Projective.project_twice hq, sub_self]) h₀

end Projection

variable {n : ℕ}

/-- An angular sector cut out by a single threshold of the cosine with
axis `a`. We allow either side of the threshold. -/
def IsSector (a : Space n) (E : Set (Space n)) : Prop :=
  ∃ t : ℝ, E = directionCos a ⁻¹' Iic t ∨ E = directionCos a ⁻¹' Ioi t

theorem IsSector.measurable {a : Space n} {E : Set (Space n)} (h : IsSector a E) :
    MeasurableSet E := by
  obtain ⟨t, rfl | rfl⟩ := h
  · exact measurableSet_Iic.preimage (directionCos_measurable _)
  · exact measurableSet_Ioi.preimage (directionCos_measurable _)

theorem IsSector.scale {a : Space n} {E : Set (Space n)} (h : IsSector a E)
    {c : ℝ} (hc : 0 < c) (q : Space n) : c • q ∈ E ↔ q ∈ E := by
  obtain ⟨t, rfl | rfl⟩ := h <;> simp only [mem_preimage, directionCos_scale _ _ hc]

theorem IsSector.flight_outgoing {a : Space n} {E : Set (Space n)} (h : IsSector a E)
    {t : ℝ} (ht : 0 < t) : flightEvent t E = E := by
  ext q
  exact h.scale (inv_pos.mpr ht) q

theorem IsSector.flight_incoming {a : Space n} {E : Set (Space n)} (h : IsSector a E)
    {t : ℝ} (ht : 0 < t) : flightEvent (-t) E = (fun q => -q) ⁻¹' E := by
  ext q
  change (-t)⁻¹ • q ∈ E ↔ -q ∈ E
  rw [inv_neg, neg_smul, ← smul_neg]
  exact h.scale (inv_pos.mpr ht) _

namespace Particle

variable (P : Particle) (V : Potential)
local notation "H" => SpaceDHilbertSpace 3

theorem angular_transfer {a : Space 3} (hs : P.S V ∈ unitary (H →L[ℂ] H))
    {x : H} {t : ℝ}
    (h : P.angularLaw a (P.S V x) (Iic t) ≠ P.angularLaw a x (Iic t)) :
    ∃ (y : H) (E : Set (Space 3)), ‖y‖ = 1 ∧ IsSector a E ∧
      (P.velocityLaw y).real E = 0 ∧ 0 < (P.velocityLaw (P.S V y)).real E := by
  let A := directionCos a ⁻¹' Iic t
  have hA : MeasurableSet A := measurableSet_Iic.preimage (directionCos_measurable a)
  let Q := P.velocityProjection hA
  have hq : ‖Q (P.S V x)‖ ^ 2 ≠ ‖Q x‖ ^ 2 := by
    intro he
    apply h
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (P.angularLaw a _).real _ = (P.angularLaw a _).real _
    rw [P.angularLaw_real a measurableSet_Iic, P.angularLaw_real a measurableSet_Iic,
      ← P.velocityProjection_weight hA, ← P.velocityProjection_weight hA]
    exact he
  rcases projection_transfer hs (P.velocityProjection_projection hA) hq with
    ⟨y, hy, hz, hp⟩ | ⟨y, hy, hz, hp⟩
  · refine ⟨y, A, hy, ⟨t, .inl rfl⟩, ?_, ?_⟩
    · rw [← P.velocityProjection_weight hA, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    · rw [← P.velocityProjection_weight hA]
      exact sq_pos_of_pos (norm_pos_iff.mpr hp)
  · have hE : IsSector a Aᶜ := ⟨t, .inr (by rw [← compl_Iic]; rfl)⟩
    have he : P.velocityProjection hA.compl = 1 - Q :=
      ContinuousLinearMap.ext fun y => P.velocityProjection_compl hA y
    refine ⟨y, Aᶜ, hy, hE, ?_, ?_⟩
    · rw [← P.velocityProjection_weight hA.compl, he, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    · rw [← P.velocityProjection_weight hA.compl, he]
      exact sq_pos_of_pos (norm_pos_iff.mpr hp)

/-- Position statistics on a fixed sector at both ends of the same
interacting trajectory. The incoming detector uses the opposite sector. -/
theorem sector_flight (h : P.Small V) (x : H) {a : Space 3} {E : Set (Space 3)}
    (hE : IsSector a E) :
    let y := (P.wave V .incoming).W x
    Tendsto (fun t => (density ((P.interacting V).U (-t) y)).real ((fun q => -q) ⁻¹' E))
      atTop (𝓝 ((P.velocityLaw x).real E)) ∧
    Tendsto (fun t => (density ((P.interacting V).U t y)).real E)
      atTop (𝓝 ((P.velocityLaw (P.S V x)).real E)) := by
  intro y
  constructor
  · refine (P.wave_flight V .incoming x hE.measurable).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Direction.time, hE.flight_incoming ht, y]
  · refine (P.small_S_flight V h x hE.measurable).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [hE.flight_outgoing ht, y]

open Gaussian Localizer

theorem ball_diagonal_distinct {p y : Space 3} {r a c : ℝ}
    (hc : c ≠ 0) (hsmall : |c| < P.ballThreshold p y r a) :
    ⟪probe p, P.S (ballStep p r c) (probe p)⟫_ℂ ≠
      ⟪probe y, P.S (ballStep p r c) (probe y)⟫_ℂ := by
  let L := region (E := ball p r) measurableSet_ball measure_ball_lt_top.ne
  let B := L.remainderBound P (probe p) (probe p) + L.remainderBound P (probe y) (probe y)
  have hB₀ : 0 ≤ B := add_nonneg (L.remainderBound_nonneg P _ _) (L.remainderBound_nonneg P _ _)
  have he : |c| * B < ‖L.firstBorn P (probe p) (probe p) - L.firstBorn P (probe y) (probe y)‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg c))
      ((lt_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hB₀)).mp (lt_min_iff.mp hsmall).2)
  have hn := L.diagonal_distinct P c (L.packet_probe P (half_pos Real.pi_pos) p)
    (L.packet_probe P (half_pos Real.pi_pos) y) (probe_norm p) (probe_norm y) hc he
  unfold Localizer.matrixElement at hn
  rw [show L.couple c = ballStep p r c from region_couple _ _ _] at hn
  exact hn

/-- A small nonzero spherical step transfers a strictly positive probability
across a directional threshold. The input is entirely outside the outgoing
sector before scattering. The threshold bound is positive when the packet
centers are at least two radii apart. -/
theorem ball_angular_transfer {p y : Space 3} {r a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hsmall : |c| < P.ballThreshold p y r a) :
    ∃ (x : H) (E : Set (Space 3)), ‖x‖ = 1 ∧ IsSector (y - p) E ∧
      (P.velocityLaw x).real E = 0 ∧ 0 < (P.velocityLaw (P.S (ballStep p r c) x)).real E := by
  have hu := (P.ball_scattering ha hc hsmall).2.1
  obtain ⟨_, _, h⟩ := P.exists_angular_change _ hu p y (P.ball_diagonal_distinct hc hsmall)
  exact P.angular_transfer _ hu h

/-- The angular effect as an actual time-of-flight experiment. -/
theorem ball_sector_experiment {p y : Space 3} {r a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hsmall : |c| < P.ballThreshold p y r a) :
    let V := ballStep p r c
    ∃ (u : H) (E : Set (Space 3)) (b : ℝ), ‖u‖ = 1 ∧ IsSector (y - p) E ∧ 0 < b ∧
      Tendsto (fun t => (density ((P.interacting V).U (-t) u)).real ((fun q => -q) ⁻¹' E))
        atTop (𝓝 0) ∧
      Tendsto (fun t => (density ((P.interacting V).U t u)).real E) atTop (𝓝 b) := by
  intro V
  obtain ⟨x, E, nx, hE, hz, hp⟩ := P.ball_angular_transfer ha hc hsmall
  have hs : P.Small V := (P.ball_scattering ha hc hsmall).1
  have ht := P.sector_flight V hs x hE
  dsimp only at ht
  rw [hz] at ht
  exact ⟨_, E, _, ((P.wave V .incoming).W.norm_map x).trans nx, hE, hp, ht⟩

end Particle
end QM.WaveOperators
