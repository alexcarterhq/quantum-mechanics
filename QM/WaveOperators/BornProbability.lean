module

public import QM.WaveOperators.WeakOptical
import Mathlib.Tactic.Ring

/-!
# Leading probabilities at weak coupling

The squared norm of any part absent in the initial state grows
quadratically. A possible norm deficit due to unequal scattering ranges
is smaller than quadratic, even without proving completeness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QM.WaveOperators.Localizer

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle)
variable {x y : H} {c : ℝ}

theorem wave_moving_limit (d : Direction) {u : ℝ → H} (hu : Tendsto u (𝓝 0) (𝓝 x)) :
    Tendsto (fun z => (P.wave (L.couple z) d).W (u z)) (𝓝 0) (𝓝 x) := by
  have ht := (tendsto_iff_dist_tendsto_zero.mp hu).add
    (tendsto_iff_dist_tendsto_zero.mp (L.wave_limit P d x))
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun z => ?_)
  refine (dist_triangle _ ((P.wave (L.couple z) d).W x) _).trans ?_
  rw [LinearIsometry.dist_map]

theorem S_eq_add (hx : L.Probe P x) (c : ℝ) :
    P.S (L.couple c) x = x + (c : ℂ) • L.response P c x :=
  sub_eq_iff_eq_add'.mp (L.response_eq P c hx)

/-- The part of the incoming interacting state left over after removing
its outgoing free channel, divided formally by the coupling. -/
def unrecovered (c : ℝ) (x : H) : H :=
  (L.waveResponse P .incoming c x - L.waveResponse P .outgoing c x) -
    (P.wave (L.couple c) .outgoing).W (L.response P c x)

theorem unrecovered_limit (hx : L.Probe P x) :
    Tendsto (fun z => L.unrecovered P z x) (𝓝 0) (𝓝 0) := by
  have ht := ((L.waveResponse_limit P .incoming hx).sub
    (L.waveResponse_limit P .outgoing hx)).sub
      (L.wave_moving_limit P .outgoing (L.response_limit P hx))
  rwa [firstScattered, sub_self] at ht

theorem deficit_eq (hx : L.Probe P x) (c : ℝ) :
    ‖x‖ ^ 2 - ‖P.S (L.couple c) x‖ ^ 2 = c ^ 2 * ‖L.unrecovered P c x‖ ^ 2 := by
  let Ω := P.wave (L.couple c) .outgoing
  let Λ := P.wave (L.couple c) .incoming
  have he : Λ.W x - Ω.W (P.S (L.couple c) x) = (c : ℂ) • L.unrecovered P c x := by
    rw [L.S_eq_add P hx c, map_add, map_smul, unrecovered, smul_sub, smul_sub]
    unfold Λ Ω
    rw [L.wave_eq_add P .incoming c hx, L.wave_eq_add P .outgoing c hx]
    abel
  rw [← show ‖Λ.W x - Ω.W (P.S (L.couple c) x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖P.S (L.couple c) x‖ ^ 2 from Ω.transfer_defect Λ x,
    he, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Any loss of probability into an unobserved channel is `o(c²)`. -/
theorem deficit_limit (hx : L.Probe P x) :
    Tendsto (fun c : ℝ => (‖x‖ ^ 2 - ‖P.S (L.couple c) x‖ ^ 2) / c ^ 2) (𝓝[≠] 0)
      (𝓝 0) := by
  have ht := (L.unrecovered_limit P hx).norm.pow 2
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [L.deficit_eq P hx z, mul_div_cancel_left₀ _ (pow_ne_zero _ (show z ≠ 0 from hz))]

/-- Any bounded linear readout that vanishes on the input has the same
leading intensity law. This includes projections onto absent channels. -/
theorem absent_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : H →L[ℂ] E) (hx : L.Probe P x) (hQ : Q x = 0) :
    Tendsto (fun c : ℝ => ‖Q (P.S (L.couple c) x)‖ ^ 2 / c ^ 2) (𝓝[≠] 0)
      (𝓝 (‖Q (L.firstScattered P x)‖ ^ 2)) := by
  have ht := ((Q.continuous.tendsto _).comp (L.response_limit P hx)).norm.pow 2
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [L.S_eq_add P hx z, map_add, hQ, zero_add, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_div_cancel_left₀ _ (pow_ne_zero _ (show z ≠ 0 from hz))]
  rfl

/-- Remove the component along the prepared unit vector. -/
def orthogonalPart (x : H) : H →L[ℂ] H :=
  1 - (innerSL ℂ x).smulRight x

theorem orthogonalPart_eq (x y : H) : orthogonalPart x y = y - ⟪x, y⟫_ℂ • x := rfl

theorem orthogonalPart_zero (nx : ‖x‖ = 1) : orthogonalPart x x = 0 := by
  simp [orthogonalPart_eq, inner_self_eq_norm_sq_to_K, nx]

theorem orthogonalPart_norm (nx : ‖x‖ = 1) (y : H) :
    ‖orthogonalPart x y‖ ^ 2 = ‖y‖ ^ 2 - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [orthogonalPart_eq]
  have hi : ⟪⟪x, y⟫_ℂ • x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, nx]
    simp
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
  rw [add_sub_cancel, norm_smul, nx, mul_one] at he
  simpa only [sq] using (eq_sub_of_add_eq' he.symm)

/-- Leading probability of failure to return to the incoming ray. -/
theorem survival_loss_limit (hx : L.Probe P x) (nx : ‖x‖ = 1) :
    Tendsto (fun c : ℝ => (1 - ‖L.matrixElement P c x x‖ ^ 2) / c ^ 2) (𝓝[≠] 0)
      (𝓝 (‖L.firstScattered P x‖ ^ 2 - ‖L.firstBorn P x x‖ ^ 2)) := by
  have ht := (L.deficit_limit P hx).add
    (L.absent_limit P (orthogonalPart x) hx (orthogonalPart_zero nx))
  rw [zero_add, orthogonalPart_norm nx, ← L.firstBorn_probe_inner P x hx] at ht
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  dsimp only [matrixElement]
  rw [orthogonalPart_norm nx, nx]
  ring

end QM.WaveOperators.Localizer
