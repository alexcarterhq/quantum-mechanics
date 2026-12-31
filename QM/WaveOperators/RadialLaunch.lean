module

public import QM.WaveOperators.PacketIntegral
public import QM.WaveOperators.GammaInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wave-number packets for comparing the two spectral transforms

The physical vector is a superposition of the exponential packets at
`z=1/t−iσp`, with a compact wave-number band, the kinetic phase and the
Dollard correction. The same vector can be analyzed in either spectral
representation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants Complex
open PhyslibAlpha.Hydrogen
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Dollard.Laplace

local notation "H" => SpaceDHilbertSpace 3

/-- Compactly supported continuous choices sufficient to test every
positive wave number. -/
structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  nonneg : 0 ≤ hi

namespace Band

variable (W : Band)

def val (p : ℝ) : ℝ := max 0 (min (p - W.lo) (W.hi - p))

theorem continuous : Continuous W.val := by unfold val; fun_prop

theorem val_nonneg (p : ℝ) : 0 ≤ W.val p := le_max_left _ _

theorem val_pos {p : ℝ} (hp : p ∈ Ioo W.lo W.hi) : 0 < W.val p :=
  lt_max_of_lt_right (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2))

theorem support {p : ℝ} (hp : W.val p ≠ 0) : p ∈ Icc W.lo W.hi := by
  have h := lt_of_le_of_ne (W.val_nonneg p) (Ne.symm hp)
  rw [val,lt_max_iff,lt_self_iff_false,false_or,lt_min_iff] at h
  exact ⟨(sub_pos.mp h.1).le,(sub_pos.mp h.2).le⟩

theorem bound (p : ℝ) : ‖(W.val p : ℂ)‖ ≤ W.hi := by
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (W.val_nonneg p)]
  by_cases hp : W.val p = 0
  · rw [hp]; exact W.nonneg
  exact max_le W.nonneg ((min_le_right _ _).trans
    (sub_le_self _ (W.pos.le.trans (W.support hp).1)))

def cover (n m : ℕ) : Band := ⟨1 / ((n : ℝ) + 1),m,by positivity,by positivity⟩

theorem covers {ρ : ℝ} (hρ : 0 < ρ) : ∃ n m : ℕ, (cover n m).val ρ ≠ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hρ
  obtain ⟨m,hm⟩ := exists_nat_gt ρ
  exact ⟨n,m,((cover n m).val_pos ⟨hn,hm⟩).ne'⟩

end Band

variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
variable (d : Direction) (W : Band)
local notation "a" => kineticCoeff A

def signum : ℝ := d.time 1

local notation "σ" => signum d

theorem signum_sq : σ ^ 2 = 1 := by cases d <;> simp [signum,Direction.time]

theorem signum_abs : |σ| = 1 := by cases d <;> simp [signum,Direction.time]

theorem signum_mul (r : ℝ) : σ * r = d.time r := by cases d <;> simp [signum,Direction.time]

def exponent (t p : ℝ) : ℂ := ((t⁻¹ : ℝ) : ℂ) - I * (↑(σ * p) : ℂ)

theorem exponent_right {t : ℝ} (ht : 0 < t) (p : ℝ) : exponent d t p ∈ right := by
  change 0 < (exponent d t p).re
  simp [exponent, ht]

def oscillate (r : ℝ) : ℂ := exp ((r : ℂ) * I)

@[simp] theorem oscillate_norm (r : ℝ) : ‖oscillate r‖ = 1 := norm_exp_ofReal_mul_I _

theorem oscillate_add (x y : ℝ) :
    oscillate (x+y) = oscillate x * oscillate y := by
  rw [oscillate,oscillate,oscillate,ofReal_add,add_mul,exp_add]

def wavePhase (t p : ℝ) : ℂ :=
  oscillate (-σ * (a / ℏ.val * p ^ 2 * t + sommerfeld A p * Real.log t))

theorem wavePhase_continuousAt (t : ℝ) {p : ℝ} (hp : 0 < p) :
    ContinuousAt (wavePhase A d t) p := by
  have hs := sommerfeld_continuousAt A hp
  unfold wavePhase oscillate
  fun_prop

def prepare (l : ℕ) (t p : ℝ) : ℂ :=
  (W.val p : ℂ) * wavePhase A d t p / (t : ℂ) ^ (l+1)

theorem prepare_continuous (l : ℕ) (t : ℝ) : Continuous (prepare A d W l t) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : 0 < p
  · exact ((continuous_ofReal.continuousAt.comp W.continuous.continuousAt).mul
      (wavePhase_continuousAt A d t hp)).div_const _
  have h : p < W.lo := (le_of_not_gt hp).trans_lt W.pos
  have he : (fun _ => (0 : ℂ)) =ᶠ[𝓝 p] prepare A d W l t := by
    filter_upwards [gt_mem_nhds h] with x hx
    have hz : W.val x = 0 := by
      by_contra hn
      exact hx.not_ge (W.support hn).1
    simp [prepare,hz]
  exact continuousAt_const.congr he

def beam (t p : ℝ) : H :=
  prepare A d W l t p • packet A P (exponent d t p)

theorem beam_integrable {t : ℝ} (ht : 0 < t) : Integrable (beam A P d W t) := by
  have hc : Continuous (beam A P d W t) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have he : Continuous (exponent d t) := by unfold exponent; fun_prop
    exact (prepare_continuous A d W l t).continuousAt.smul
      (((packet_analytic A P) _ (exponent_right d ht p)).continuousAt.comp he.continuousAt)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc W.lo W.hi) isCompact_Icc
  intro p hp
  apply W.support
  intro h
  exact hp (by simp [beam,prepare,h])

def launch (t : ℝ) : H := ∫ p, beam A P d W t p

def ratio (k : ℝ) (l : ℕ) (z : ℂ) (ρ : ℝ) : ℂ :=
  logDerivative A k l z ρ / factor A k l z ρ

theorem ratio_measurable (k : ℝ) (l : ℕ) :
    Measurable (fun x : ℂ × ℝ => ratio A k l x.1 x.2) := by
  unfold ratio logDerivative factor index charge pole
  fun_prop

def integralRatio (k : ℝ) (l : ℕ) (t ρ : ℝ) : ℂ :=
  ∫ p, prepare A d W l t p * ratio A k l (exponent d t p) ρ

variable (V : RadialTransform A)

theorem amplitude_measurable :
    AEStronglyMeasurable (amplitude A P V) volume := by
  have hf : Measurable (fun ξ => factor A V.k l (κ A) (waveNumber ξ)) := by
    have hm := waveNumber_continuous.measurable
    unfold factor index pole charge
    fun_prop
  exact hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)

theorem launch_transform {t : ℝ} (ht : 0 < t) :
    V.map (launch A P d W t) =ᵐ[volume] fun ξ =>
      amplitude A P V ξ * integralRatio A d W V.k l t (waveNumber ξ) := by
  let f := fun p ξ => amplitude A P V ξ *
    (prepare A d W l t p * ratio A V.k l (exponent d t p) (waveNumber ξ))
  have hf : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
    have h₁ := (amplitude_measurable A P V).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)))
    have h₂ : Measurable (fun u : ℝ × Space 3 => prepare A d W l t u.1 *
        ratio A V.k l (exponent d t u.1) (waveNumber u.2)) := by
      have hm : Measurable (fun u : ℝ × Space 3 => (exponent d t u.1,waveNumber u.2)) := by
        have he : Measurable (exponent d t) := by unfold exponent; fun_prop
        exact (he.comp measurable_fst).prodMk (waveNumber_continuous.measurable.comp measurable_snd)
      have hr := (ratio_measurable A V.k l).comp hm
      simp only [Function.comp_def] at hr
      exact ((prepare_continuous A d W l t).measurable.comp measurable_fst).mul hr
    have hj := h₁.mul h₂.aestronglyMeasurable
    exact hj.congr (Eventually.of_forall fun _ => rfl)
  rw [launch, ← V.map.integral_comp_comm (beam_integrable A P d W ht)]
  refine (integral_l2_ae (V.map.integrable_comp (beam_integrable A P d W ht)) hf ?_).trans ?_
  · refine Eventually.of_forall fun p => ?_
    rw [beam, map_smul]
    filter_upwards [Lp.coeFn_smul (prepare A d W l t p) (V.map (packet A P (exponent d t p))),
      packet_transform A P V (exponent_right d ht p)] with ξ hs he
    rw [hs,Pi.smul_apply,smul_eq_mul,he]
    exact mul_left_comm (prepare A d W l t p) (amplitude A P V ξ)
      (ratio A V.k l (exponent d t p) (waveNumber ξ))
  · refine Eventually.of_forall fun ξ => ?_
    simp only [f,integralRatio,integral_const_mul]

end QM.WaveOperators.Dollard.Laplace
