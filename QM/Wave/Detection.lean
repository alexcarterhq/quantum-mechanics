module

public import QM.Wave.Window
public import QM.Wave.Fourier

/-!
# Sharp momentum detectors

Fourier transformation transports the frequency projections to physical
momentum events. Their projected norms agree with the momentum Born measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace QM.Wave

variable {s : Set ℝ}

namespace FreeParticle

variable (P : FreeParticle)

/-- A sharp momentum detector on position-space states. -/
def momentumProjection (hs : MeasurableSet s) : Hilbert →L[ℂ] Hilbert :=
  fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    window (hs.preimage P.momentum_continuous.measurable) ∘L
    fourier.toContinuousLinearEquiv.toContinuousLinearMap

theorem fourier_momentumProjection (hs : MeasurableSet s) (ψ : Hilbert) :
    fourier (P.momentumProjection hs ψ) =
      window (hs.preimage P.momentum_continuous.measurable) (fourier ψ) :=
  fourier.apply_symm_apply _

theorem momentumProjection_isStarProjection (hs : MeasurableSet s) :
    IsStarProjection (P.momentumProjection hs) := by
  constructor
  · change P.momentumProjection hs * P.momentumProjection hs = P.momentumProjection hs
    apply ContinuousLinearMap.ext
    intro ψ
    change P.momentumProjection hs (P.momentumProjection hs ψ) = _
    apply fourier.injective
    simp only [fourier_momentumProjection, window_idempotent]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro ψ φ
    change ⟪P.momentumProjection hs ψ, φ⟫ = ⟪ψ, P.momentumProjection hs φ⟫
    rw [← fourier.inner_map_map, ← fourier.inner_map_map ψ, fourier_momentumProjection,
      fourier_momentumProjection, window_inner]

/-- Countable additivity in the strong operator topology for physical momentum events. -/
theorem momentumProjection_hasSum {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (ψ : Hilbert) :
    HasSum (fun i => P.momentumProjection (hA i) ψ)
      (P.momentumProjection (MeasurableSet.iUnion hA) ψ) := by
  have hm := P.momentum_continuous.measurable
  have hd' : Pairwise fun i j => Disjoint (P.momentum ⁻¹' A i) (P.momentum ⁻¹' A j) :=
    fun _ _ hij => Disjoint.preimage _ (hd hij)
  have h := (window_hasSum (fun i => (hA i).preimage hm) hd' (fourier ψ)).map
    fourier.symm fourier.symm.continuous
  have he : window ((MeasurableSet.iUnion hA).preimage hm) =
      window (MeasurableSet.iUnion fun i => (hA i).preimage hm) := by
    have hc {s r : Set ℝ} (hs : MeasurableSet s) (hr : MeasurableSet r) (e : s = r) :
        window hs = window hr := by subst r; rfl
    exact hc _ _ (preimage_iUnion)
  change HasSum _ (fourier.symm (window ((MeasurableSet.iUnion hA).preimage hm) (fourier ψ)))
  rw [he]
  exact h

/-- The pushforward probability and the projective measurement probability agree. -/
theorem momentumProjection_norm_sq (hs : MeasurableSet s) (ψ : Hilbert) :
    ‖P.momentumProjection hs ψ‖ ^ 2 = (P.measureMomentum ψ).real s := by
  rw [← fourier.norm_map (P.momentumProjection hs ψ), fourier_momentumProjection,
    window_norm_sq, measureMomentum, momentumLaw_real _ _ hs]

/-- A projection-valued observable gives the same exact half-band prediction. -/
theorem packet_projection_lower_half {K : ℝ} (hK : 0 < K) (t : ℝ) :
    ‖P.momentumProjection (measurableSet_Icc (a := 0) (b := Real.pi * P.hbar * K))
      (P.propagator t (packet K))‖ ^ 2 = 1 / 2 := by
  rw [momentumProjection_norm_sq, packet_lower_half _ hK]

end FreeParticle

end QM.Wave

end
