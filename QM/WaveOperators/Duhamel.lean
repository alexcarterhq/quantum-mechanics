module

public import QM.WaveOperators.Cook
public import QM.WaveOperators.Volterra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Duhamel's formula and reverse Cook convergence

Write `A − B = N M` on the common self-adjoint domain. A scalar integrable
majorant of `‖M U₀(s) N‖` with half-line integral below `ℏ` transfers
integrability of `M U₀(·) x` to `M U(·) x`. This supplies Cook's criterion
for the reversed pair of Hamiltonians.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QM.WaveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Direction.time_zero (d : Direction) : d.time 0 = 0 := by
  cases d <;> simp [time]

theorem Direction.time_sub (d : Direction) (t s : ℝ) :
    d.time (t - s) = d.time t + -(d.time s) := by
  cases d <;> simp [time, sub_eq_add_neg, add_comm]

/-- A bounded factored difference of operators with the same domain. -/
structure Factored (A B : H →ₗ.[ℂ] H) (M N : H →L[ℂ] H) : Prop where
  domain : A.domain = B.domain
  difference : ∀ (x : H) (hx : x ∈ A.domain) (hy : x ∈ B.domain),
    A ⟨x, hx⟩ - B ⟨x, hy⟩ = N (M x)

namespace Factored

variable {A B : H →ₗ.[ℂ] H} {M N : H →L[ℂ] H} (p : Factored A B M N)
variable (h : Hbar) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (d : Direction)

local notation "U" => (Dynamics.ofHamiltonian h A ha)
local notation "U₀" => (Dynamics.ofHamiltonian h B hb)

include p in
/-- Duhamel's formula on the operator domain, with the sign determined by
the incoming or outgoing time convention. -/
theorem duhamel (x : A.domain) (t : ℝ) :
    (U).U (d.time t) x - (U₀).U (d.time t) x =
      ∫ s in (0 : ℝ)..t, d.time 1 • ((-Complex.I / (h.val : ℂ)) •
        (U₀).U (d.time (t - s)) (N (M ((U).U (d.time s) x)))) := by
  let F := fun s : ℝ => d.time 1 • ((-Complex.I / (h.val : ℂ)) •
    (U₀).U (-(d.time s)) (N (M ((U).U (d.time s) x))))
  have hc : Continuous F := by
    have hc₁ : Continuous (fun s => (U).U (d.time s) x) :=
      ((U).group.continuous x).comp d.continuous
    have hc₂ := (U₀).action_continuous d.continuous.neg
      (N.continuous.comp (M.continuous.comp hc₁))
    exact (hc₂.const_smul _).const_smul _
  have hd (s : ℝ) : HasDerivAt (path h hb ha d x) (F s) s := by
    have hx := Spectral.preserves_domain A ha h x (d.time s)
    have hy : Spectral.evolve A ha h (d.time s) x ∈ B.domain := p.domain ▸ hx
    have he := (compareAt_derivative h hb ha x (d.time s) hy).scomp s (d.derivative s)
    have hdif : B ⟨_, hy⟩ - A ⟨_, hx⟩ = -N (M ((U).U (d.time s) x)) := by
      rw [← neg_sub, p.difference _ hx hy]
      rfl
    rw [hdif, map_neg, smul_neg, ← neg_smul, ← neg_div] at he
    exact he
  have hi := hc.intervalIntegrable (μ := volume) 0 t
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  have h₀ : path h hb ha d x 0 = (x : H) := by
    change (U₀).U (-(d.time 0)) ((U).U (d.time 0) x) = _
    rw [d.time_zero, neg_zero, Dynamics.zero, Dynamics.zero]
  have ht : (U₀).U (d.time t) (path h hb ha d x t) = (U).U (d.time t) x :=
    (U₀).cancel' _ _
  have hq := congrArg ((U₀).U (d.time t)) hI
  rw [map_sub, ht, h₀, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at hq
  refine hq.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [F]
  rw [ContinuousLinearMap.map_smul_of_tower, map_smul, Dynamics.compose, d.time_sub]

variable {K : ℝ → ℝ} (hK : IntegrableOn K (Ioi 0))
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ y : H,
      ‖M ((Dynamics.ofHamiltonian h B hb).U (d.time t) (N y))‖ ≤ ‖y‖ * K t)

include p hK hbound in
/-- The only occurrence of interacting evolution on the right is folded
against the free localized propagation bound. -/
theorem duhamel_bound (x : A.domain) (t : ℝ) (ht : 0 < t) :
    h.val * ‖M ((U).U (d.time t) x)‖ ≤ h.val * ‖M ((U₀).U (d.time t) x)‖ +
      ∫ s in (0 : ℝ)..t, ‖M ((U).U (d.time s) x)‖ * K (t - s) := by
  let y := fun s : ℝ => M ((U).U (d.time s) x)
  let F := fun s : ℝ => d.time 1 • ((-Complex.I / (h.val : ℂ)) •
    (U₀).U (d.time (t - s)) (N (y s)))
  have cy : Continuous y :=
    M.continuous.comp (((U).group.continuous x).comp d.continuous)
  have cf : Continuous F := by
    have hc := (U₀).action_continuous
      (d.continuous.comp ((continuous_const (y := t)).sub continuous_id))
      (N.continuous.comp cy)
    exact (hc.const_smul _).const_smul _
  have hi := cf.intervalIntegrable (μ := volume) 0 t
  have hiK : IntervalIntegrable (fun s => K (t - s)) volume 0 t := by
    have hk := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (hK.mono_set (Ioc_subset_Ioi_self))
    simpa only [sub_zero, sub_self] using (hk.comp_sub_left t).symm
  have hconv : h.val * ‖M (∫ s in (0 : ℝ)..t, F s)‖ ≤
      ∫ s in (0 : ℝ)..t, ‖y s‖ * K (t - s) := by
    rw [← M.intervalIntegral_comp_comm hi]
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm ht.le) h.2.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have cm : Continuous (fun s => h.val * ‖M (F s)‖) :=
      continuous_const.mul (M.continuous.comp cf).norm
    refine intervalIntegral.integral_mono_on ht.le (cm.intervalIntegrable _ _)
      (hiK.continuousOn_mul cy.norm.continuousOn) ?_
    intro s hs
    unfold F
    rw [ContinuousLinearMap.map_smul_of_tower, map_smul, norm_smul, Real.norm_eq_abs,
      d.abs_time, abs_one, one_mul, norm_smul, norm_div, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2, ← mul_assoc,
      mul_one_div_cancel h.2.ne', one_mul]
    exact hbound _ (sub_nonneg.mpr hs.2) (y s)
  rw [show (∫ s in (0 : ℝ)..t, F s) = _ from (p.duhamel h ha hb d x t).symm, map_sub] at hconv
  have htri := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (M ((U).U (d.time t) x)) (M ((U₀).U (d.time t) x))) h.2.le
  rw [mul_sub] at htri
  exact sub_le_iff_le_add'.mp (htri.trans hconv)

include p hK hbound in
theorem interacting_integrable (hK₀ : ∀ t, 0 ≤ K t)
    (hsmall : (∫ t in Ioi (0 : ℝ), K t) < h.val) (x : A.domain)
    (hx : IntegrableOn (fun t => ‖M ((U₀).U (d.time t) x)‖) (Ioi 0)) :
    IntegrableOn (fun t => ‖M ((U).U (d.time t) x)‖) (Ioi 0) :=
  volterra_integrable (hx.const_mul h.val) (fun _ => mul_nonneg h.2.le (norm_nonneg _))
    (M.continuous.comp (((U).group.continuous x).comp d.continuous)).norm
    (fun _ => norm_nonneg _) hK hK₀ hsmall (p.duhamel_bound h ha hb d hK hbound x)

include p hK hbound in
/-- A one-sided smallness criterion for existence of the reverse Møller
operator. For an existing forward wave operator this gives surjectivity. -/
theorem reverse_cook (hK₀ : ∀ t, 0 ≤ K t)
    (hsmall : (∫ t in Ioi (0 : ℝ), K t) < h.val) (S : Set H)
    (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (href : ∀ x ∈ S, x ∈ B.domain ∧
      IntegrableOn (fun t => ‖M ((U₀).U (d.time t) x)‖) (Ioi 0)) :
    Nonempty (WaveOperator U₀ U d) := by
  apply cook h hb ha d S hdense
  intro x hx
  obtain ⟨hx₀, hi⟩ := href x hx
  have hx' : x ∈ A.domain := by rw [p.domain]; exact hx₀
  let y : A.domain := ⟨x, hx'⟩
  have hg := p.interacting_integrable h ha hb d hK hbound hK₀ hsmall y hi
  refine ⟨hx', 0, _, hg.const_mul ‖N‖, fun t _ => ?_⟩
  have ht := Spectral.preserves_domain A ha h y (d.time t)
  have ht' : Spectral.evolve A ha h (d.time t) y ∈ B.domain := by
    rw [← p.domain]
    exact ht
  refine ⟨ht', ?_⟩
  rw [norm_sub_rev, p.difference _ ht ht']
  exact N.le_opNorm _

end Factored
end QM.WaveOperators
