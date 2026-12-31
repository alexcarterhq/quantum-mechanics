module

public import QM.WaveOperators.DollardShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Large-time form of the ordinary Coulomb comparison

The unmodified comparison follows the limiting Dollard isometry
applied to the *opposite* logarithmic phase. The input to that
isometry now depends on time, so this requires the quantitative
estimate, beyond pointwise strong convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace FourierTransform SchwartzMap Laplacian

namespace QM.WaveOperators.Dollard

local notation "H" => SpaceDHilbertSpace 3
local notation "F" => fourierUnitary 3
variable (A : HydrogenAtom 3) (d : Direction)
local notation "P" => particle A
local notation "U₀" => Particle.reference (particle A) 3

/-- Apply the ordinary free dynamics with no logarithmic modifier. -/
abbrev ordinary (t : ℝ) : H →L[ℂ] H := comparison (atom A) U₀ (d.time t)

/-- The comparison after undoing the incoming or outgoing logarithmic phase. -/
def unshifted (t : ℝ) : H →L[ℂ] H :=
  (wave A d).toContinuousLinearMap.comp ((F).symm.toLinearIsometry.toContinuousLinearMap.comp
    (((modifier A).U (-(d.time (Real.log t)))).comp (F).toLinearIsometry.toContinuousLinearMap))

theorem unshifted_apply (t : ℝ) (x : H) :
    unshifted A d t x = wave A d (shift A (-(d.time (Real.log t))) x) := rfl

theorem unshifted_dist (t : ℝ) (x y : H) :
    dist (unshifted A d t x) (unshifted A d t y) = dist x y := by
  rw [unshifted_apply, unshifted_apply, LinearIsometry.dist_map, shift_dist]

theorem compare_cancel (t : ℝ) (x : H) :
    compare A d t (shift A (-(d.time (Real.log t))) x) = ordinary A d t x := by
  rw [compare_shift, shift_add, add_neg_cancel, shift_zero]

private theorem log_power_limit (n : ℕ) :
    Tendsto (fun t => Real.log t ^ n / t) atTop (𝓝 0) := by
  simpa only [Real.rpow_one, Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) zero_lt_one).tendsto_div_nhds_zero

theorem ordinary_rate_limit (C : ℝ) :
    Tendsto (fun t => (5 + 3 * Real.log t ^ 2) * C * (tail t + screenLoss t)) atTop (𝓝 0) := by
  have ht := (((((log_power_limit 4).const_mul 6).add ((log_power_limit 3).const_mul 6)).add
    ((log_power_limit 2).const_mul 22)).add ((log_power_limit 1).const_mul 10)).add
    ((log_power_limit 0).const_mul 20)
  have hc := ht.const_mul C
  simp only [mul_zero, add_zero] at hc
  refine hc.congr (fun t => ?_)
  unfold tail screenLoss
  ring

namespace Test

variable (u : Test)

theorem twist_state (r : ℝ) : (u.twist A r).state = shift A r u.state := by
  rw [shift, fourier_state, state, twist_vector]

theorem twist_add (r s : ℝ) : (u.twist A r).twist A s = u.twist A (s+r) := by
  have he : ((u.twist A r).twist A s).f = (u.twist A (s+r)).f := by
    funext ξ
    rw [twist_apply, twist_apply, twist_apply, phase_exponent, phase_exponent, phase_exponent,
      Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
  exact (show ∀ u v : Test, u.f = v.f → u = v by
    rintro ⟨f,_,_,_⟩ ⟨g,_,_,_⟩ (h : f = g); subst g; rfl) _ _ he

theorem twist_cost (r : ℝ) : (u.twist A r).cost A ≤ (5 + 3 * r ^ 2) * u.cost A := by
  have hb : (u.twist A r).laplaceBound A ≤ (5 + 3 * r ^ 2) * u.laplaceBound A := by
    unfold laplaceBound conjugated
    simp only [Dynamics.norm, twist_add]
    refine (add_le_add (add_le_add (u.laplace_bound A (0+r)) (u.laplace_bound A (1+r)))
      (u.laplace_bound A (-1+r))).trans_eq ?_
    unfold laplaceBound conjugated
    simp only [Dynamics.norm]
    ring
  unfold cost momentBound
  have hp := (P).velocityScale_pos
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity)).trans_eq (by ring)

theorem ordinary_error {t : ℝ} (ht : 0 < t) :
    dist (ordinary A d t u.state) (unshifted A d t u.state) ≤
      (5 + 3 * Real.log t ^ 2) * u.cost A * (tail t + screenLoss t) := by
  let r := -(d.time (Real.log t))
  have he := (u.twist A r).wave_error A d ht
  rw [twist_state, compare_cancel] at he
  rw [dist_comm, dist_eq_norm, unshifted_apply]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · simpa only [r, neg_sq, show d.time (Real.log t) ^ 2 = Real.log t ^ 2 by
      cases d <;> simp [Direction.time]] using u.twist_cost A r
  · have h : 0 ≤ tail t := by
      unfold tail
      exact div_nonneg (by nlinarith [sq_nonneg (Real.log t + 1)]) ht.le
    exact add_nonneg h (by unfold screenLoss; positivity)

theorem ordinary_close :
    Tendsto (fun t => dist (ordinary A d t u.state) (unshifted A d t u.state)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ordinary_rate_limit (u.cost A))
    (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_gt_atTop 0).mono fun _ ht => u.ordinary_error A d ht)

end Test

private theorem close_span (x : H) (hx : x ∈ Submodule.span ℂ (range Test.state)) :
    Tendsto (fun t => ordinary A d t x - unshifted A d t x) atTop (𝓝 0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [dist_eq_norm] using u.ordinary_close A d
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add, add_sub_add_comm, add_zero] using hx.add hy
  | smul c x _ hx =>
    simpa only [map_smul, smul_sub, smul_zero] using hx.const_smul c

/-- On arbitrary states the difference tends to zero in Hilbert norm. -/
theorem ordinary_close (x : H) :
    Tendsto (fun t => dist (ordinary A d t x) (unshifted A d t x)) atTop (𝓝 0) := by
  have hd : x ∈ closure (Submodule.span ℂ (range Test.state) : Set H) := by
    change x ∈ (Submodule.span ℂ (range Test.state)).topologicalClosure
    rw [Test.dense]
    trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
  have ht := Metric.tendsto_nhds.mp (close_span A d u hu) (ε / 3) (by positivity)
  filter_upwards [ht] with t h
  rw [dist_zero_right, ← dist_eq_norm] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (dist_triangle _ (ordinary A d t u) _) ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (unshifted A d t u) _)) ?_
  rw [unshifted_dist, dist_comm u x, dist_comparison]
  linarith

end QM.WaveOperators.Dollard
