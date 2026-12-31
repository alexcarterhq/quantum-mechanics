module

public import QM.WaveOperators.RadialLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matching the two spectral limits

Undo the free comparison on a launched packet, including the logarithmic
phase. The scaled bound gives strong convergence in the free transform.
The definition of the wave operator then fixes the limit in the distorted
transform. A subsequence identifies the two scalar limits almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Complex
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.Laplace

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3

private theorem build_limit {u : ℝ → H} {f : ℝ → Space 3 → ℂ}
    {g : Space 3 → ℂ} {b : Space 3 → ℂ}
    (he : ∀ t, 0 < t → u t =ᵐ[volume] f t)
    (hg : ∀ᵐ ξ ∂volume, Tendsto (fun t => f t ξ) atTop (𝓝 (g ξ)))
    (hb : MemLp b 2 volume)
    (hh : ∀ᵐ ξ ∂volume, ∀ t, 1 ≤ t → ‖f t ξ‖ ≤ ‖b ξ‖) :
    ∃ v : H, v =ᵐ[volume] g ∧ Tendsto u atTop (𝓝 v) := by
  have hm : AEStronglyMeasurable g volume := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ) (f := fun t => f (max 1 t))
      (fun t => (Lp.aestronglyMeasurable _).congr (he _ (zero_lt_one.trans_le (le_max_left _ t)))) ?_
    filter_upwards [hg] with ξ hξ
    refine hξ.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [max_eq_right ht]
  have hi : MemLp g 2 volume := by
    refine hb.mono hm ?_
    filter_upwards [hg,hh] with ξ hξ h
    exact le_of_tendsto hξ.norm (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using h _ ht)
  refine ⟨hi.toLp _,hi.coeFn_toLp,tendsto_L2 f hb ?_ ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using he t ht
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    filter_upwards [hh] with ξ h using h t ht
  · filter_upwards [hg,hi.coeFn_toLp] with ξ hξ h
    rwa [h]

private theorem identify_limit {u : ℝ → H} {v : H} {f : ℝ → Space 3 → ℂ}
    {g : Space 3 → ℂ}
    (hu : Tendsto u atTop (𝓝 v)) (he : ∀ t, 0 < t → u t =ᵐ[volume] f t)
    (hg : ∀ᵐ ξ ∂volume, Tendsto (fun t => f t ξ) atTop (𝓝 (g ξ))) :
    v =ᵐ[volume] g := by
  obtain ⟨n,hn,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae'
  have hh (i : ℕ) : ∀ᵐ ξ ∂volume, 0 < n i → u (n i) ξ = f (n i) ξ := by
    by_cases h : 0 < n i
    · filter_upwards [he _ h] with ξ hξ _ using hξ
    exact Eventually.of_forall fun _ hx => (h hx).elim
  filter_upwards [hs,hg,ae_all_iff.mpr hh] with ξ hξ h₁ h₂
  refine tendsto_nhds_unique (hξ.congr' ?_) (h₁.comp hn)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi using h₂ i hi

variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
variable (d : Direction) (W : Band)
local notation "σ" => signum d
local notation "U₀" => Particle.reference (particle A) 3

def decode (t : ℝ) (u : H) : H :=
  shift A (-(d.time (Real.log t))) ((U₀).U (-(d.time t)) u)

theorem compare_decode (t : ℝ) (u : H) :
    compare A d t (decode A d t u) = (atom A).U (-(d.time t)) u := by
  rw [decode,compare_shift,shift_add,add_neg_cancel,shift_zero,comparison_apply,Dynamics.cancel']

theorem decode_limit {u : ℝ → H} {v : H}
    (h : Tendsto (fun t => F (decode A d t (u t))) atTop (𝓝 v)) :
    Tendsto (fun t => (distorted A d).map ((atom A).U (-(d.time t)) (u t))) atTop (𝓝 v) := by
  have hv := (F).symm.continuousAt.tendsto.comp h
  simp only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] at hv
  have hw : Tendsto (fun t => (atom A).U (-(d.time t)) (u t)) atTop
      (𝓝 (wave A d ((F).symm v))) := by
    refine (converges A d _).congr_dist ?_
    refine (tendsto_iff_dist_tendsto_zero.mp hv).congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← compare_decode A d t,compare_dist,dist_comm]
  have hb := (distorted A d).map.continuous.continuousAt.tendsto.comp hw
  change Tendsto _ _ (𝓝 (F (back A d (wave A d ((F).symm v))))) at hb
  rw [back_apply, (F).apply_symm_apply] at hb
  exact hb

theorem free_phase (t : ℝ) (ξ : Space 3) :
    phase ℏ (-(d.time (Real.log t))) (symbol A ξ) *
      phase ℏ (-(d.time t)) ((particle A).energy ξ) =
        compensation A d 0 t (waveNumber ξ) := by
  rw [phase,phase,← exp_add,← add_mul,← ofReal_add,compensation,oscillate,
    ← symbol_waveNumber,energy_waveNumber,← signum_mul,← signum_mul,charge,neg_zero,zero_div]
  congr 3
  ring

theorem interacting_phase (t : ℝ) (ξ : Space 3) :
    phase ℏ (-(d.time t)) ((particle A).energy ξ) =
      compensation A d A.k t (waveNumber ξ) := by
  rw [phase,compensation,oscillate,energy_waveNumber,← signum_mul]
  have he : charge A A.k = sommerfeld A := rfl
  rw [he]
  congr 3
  ring

variable (V : RadialTransform A)

def representative (t : ℝ) (ξ : Space 3) : ℂ :=
  amplitude A P V ξ * (compensation A d V.k t (waveNumber ξ) *
    integralRatio A d W V.k l t (waveNumber ξ))

def asymptote (ξ : Space 3) : ℂ :=
  amplitude A P V ξ * (sample A W (waveNumber ξ) * residue A d V.k l (waveNumber ξ))

theorem spectral_tendsto :
    ∀ᵐ ξ ∂volume, Tendsto (fun t => representative A P d W V t ξ) atTop
      (𝓝 (asymptote A P d W V ξ)) := by
  filter_upwards [ae_nonzero] with ξ hξ
  exact (compensated_limit A d W V.k l (waveNumber_pos hξ)).const_mul _

theorem decode_ae {t : ℝ} (ht : 0 < t) :
    F (decode A d t (launch A P d W t)) =ᵐ[volume] representative A P d W (plain A) t := by
  let y := launch A P d W t
  rw [decode,fourier_shift]
  refine (modifier_ae A _ _).trans ?_
  filter_upwards [(particle A).free_frequency (-(d.time t)) y,
    launch_transform A P d W (plain A) ht] with ξ h₁ h₂
  change F y ξ = _ at h₂
  change phase ℏ _ _ * F ((U₀).U _ y) ξ = _
  change F ((U₀).U _ y) ξ = phase ℏ _ _ * F y ξ at h₁
  rw [h₁,h₂,← mul_assoc,free_phase]
  exact mul_left_comm _ _ _

theorem distorted_ae {t : ℝ} (ht : 0 < t) :
    (distorted A d).map ((atom A).U (-(d.time t)) (launch A P d W t)) =ᵐ[volume]
      representative A P d W (distorted A d) t := by
  refine (distorted_evolve A d _ _).trans ?_
  filter_upwards [launch_transform A P d W (distorted A d) ht] with ξ h
  rw [h,interacting_phase]
  exact mul_left_comm _ _ _

theorem free_factor (ρ : ℝ) : factor A 0 l (κ A) ρ =
    (↑(massFactor A ρ ^ (l+1)) : ℂ) := by
  have hi : index l 0 = (↑(l+1 : ℕ) : ℂ) := by simp [index]
  rw [factor,charge,neg_zero,zero_div,neg_zero,hi,cpow_natCast,cpow_natCast,← mul_pow,pole_mul]
  unfold massFactor
  push_cast
  rw [add_comm]

theorem free_majorant {ξ : Space 3} (hξ : ξ ≠ 0) {t : ℝ} (ht : 1 ≤ t) :
    ‖representative A P d W (plain A) t ξ‖ ≤
      ‖(freeBound A W l : ℂ) * F (PartialWave.weighted A P 0) ξ‖ := by
  have hρ := waveNumber_pos hξ
  have hi := integral_free_bound A d W l ht hρ
  rw [scaled_integral A d W 0 l (zero_lt_one.trans_le ht) hρ] at hi
  rw [representative,amplitude,show (plain A).k = 0 from rfl,free_factor,norm_mul,norm_mul,
    norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos (massFactor_pos A _) _),
    norm_mul (freeBound A W l : ℂ),
    norm_real,Real.norm_eq_abs,abs_of_nonneg (freeBound_nonneg A W l),mul_right_comm]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

theorem match_band :
    asymptote A P d W (distorted A d) =ᵐ[volume] asymptote A P d W (plain A) := by
  obtain ⟨v,hv,ht⟩ := build_limit (fun _ h => decode_ae A P d W h)
    (spectral_tendsto A P d W (plain A))
    ((Lp.memLp (F (PartialWave.weighted A P 0))).const_mul (freeBound A W l : ℂ))
    (ae_nonzero.mono fun _ hξ _ ht => free_majorant A P d W hξ ht)
  exact (identify_limit (decode_limit A d ht) (fun _ h => distorted_ae A P d W h)
    (spectral_tendsto A P d W (distorted A d))).symm.trans hv

end QM.WaveOperators.Dollard.Laplace
