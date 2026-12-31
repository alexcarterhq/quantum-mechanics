module

public import QM.WaveOperators.DollardOrdinary
import Mathlib.Tactic.Ring

/-!
# Necessity of the logarithmic Coulomb phase

If the ordinary comparison converged on a state then multiplying time
by any positive constant would preserve the limit. In the Dollard
description this is precisely invariance under every logarithmic phase.
For nonzero coupling the generator has zero kernel, so the only such
state is zero.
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
local notation "U₀" => Particle.reference (particle A) 3

theorem unshifted_rescale {t : ℝ} (ht : 0 < t) (r : ℝ) (x : H) :
    unshifted A d (Real.exp (-(d.time r)) * t) x = unshifted A d t (shift A r x) := by
  rw [unshifted_apply, unshifted_apply, shift_add, Real.log_mul (Real.exp_ne_zero _) ht.ne',
    Real.log_exp, Direction.time_add, show d.time (-(d.time r)) = -r by
      cases d <;> simp [Direction.time], show -(-r + d.time (Real.log t)) =
      -(d.time (Real.log t)) + r by ring]

theorem fixed_of_limit {x y : H} (hx : Tendsto (fun t => ordinary A d t x) atTop (𝓝 y))
    (r : ℝ) : shift A r x = x := by
  have hu : Tendsto (fun t => unshifted A d t x) atTop (𝓝 y) :=
    hx.congr_dist (ordinary_close A d x)
  have hv := hu.comp (tendsto_id.const_mul_atTop (Real.exp_pos (-(d.time r))))
  have hw : Tendsto (fun t => unshifted A d t (shift A r x)) atTop (𝓝 y) := by
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact unshifted_rescale A d ht r x
  apply dist_eq_zero.mp
  have hd := hw.dist hu
  simp only [unshifted_dist, dist_self] at hd
  exact tendsto_nhds_unique tendsto_const_nhds hd

theorem symbol_ne (hk : A.k ≠ 0) {ξ : Space 3} (hξ : ξ ≠ 0) : symbol A ξ ≠ 0 := by
  rw [symbol_eq]
  exact mul_ne_zero (neg_ne_zero.mpr hk)
    (inv_ne_zero (norm_ne_zero_iff.mpr (smul_ne_zero (P).velocityScale_pos.ne' hξ)))

theorem fixed_zero (hk : A.k ≠ 0) {x : H} (hx : ∀ r, shift A r x = x) : x = 0 := by
  have hs := multiplier_selfAdjoint (symbol_measurable A)
  let B := multiplier (symbol A)
  have he : (fun t => Spectral.evolve B hs ℏ t (F x)) = fun _ => F x := by
    funext t
    exact (fourier_shift A t x).symm.trans (congrArg (F) (hx t))
  have hm := (Spectral.domain_iff_differentiable B hs ℏ (F x) 0).mpr
    (by rw [he]; exact differentiableAt_const _)
  have hz : B ⟨F x, hm⟩ = 0 := by
    rw [← Spectral.generator_at_zero ℏ B hs ⟨_,hm⟩]
    change (Complex.I * (ℏ.val : ℂ)) • deriv (fun r => Spectral.evolve B hs ℏ r (F x)) 0 = 0
    rw [he, deriv_const', smul_zero]
  have ha := multiplier_apply (g := symbol A) ⟨F x,hm⟩
  rw [show multiplier (symbol A) ⟨F x,hm⟩ = 0 from hz] at ha
  apply (F).injective
  rw [map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [ha, ae_nonzero, Lp.coeFn_zero ℂ 2 (volume : Measure (Space 3))] with ξ hξ hne h₀
  have hm' : (symbol A ξ : ℂ) * F x ξ = 0 := hξ.symm.trans h₀
  exact (mul_eq_zero.mp hm').resolve_left (Complex.ofReal_ne_zero.mpr (symbol_ne A hk hne))

/-- Ordinary free asymptotes in a Coulomb field are impossible for every
nonzero free vector. -/
theorem ordinary_iff (hk : A.k ≠ 0) (x : H) :
    (∃ y, Tendsto (fun t => ordinary A d t x) atTop (𝓝 y)) ↔ x = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    exact fixed_zero A hk (fixed_of_limit A d hy)
  · rintro rfl
    exact ⟨0, by simp⟩

theorem ordinary_space (hk : A.k ≠ 0) :
    convergentStates (atom A) U₀ d = ⊥ := by
  ext x
  exact ordinary_iff A d hk x

theorem no_ordinary_wave (hk : A.k ≠ 0) :
    ¬ Nonempty (WaveOperator (atom A) U₀ d) := by
  rw [WaveOperator.exists_iff, ordinary_space A d hk]
  have hu := Gaussian.packet_unit (0 : Space 3)
  let : Nontrivial (↥H) := ⟨_, 0, norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)⟩
  exact bot_ne_top

end QM.WaveOperators.Dollard
