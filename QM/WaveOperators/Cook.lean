module

public import QM.WaveOperators.Limit
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cook's criterion for self-adjoint Hamiltonians

We differentiate the comparison only on reference trajectories lying in
both Hamiltonian domains. An integrable scalar majorant for the difference
of the two Hamiltonians along those trajectories is enough. The bound and
domain condition may start at a state-dependent time and need only hold
on a total family of initial vectors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace QM.WaveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Product rule with a strongly continuous unitary group. The derivative
of its action is required only on the single frozen vector `f t`. -/
theorem Dynamics.action_derivative (V : Dynamics H)
    {s : ℝ → ℝ} {f : ℝ → H} {v w : H} {t : ℝ}
    (hs : ContinuousAt s t) (hf : HasDerivAt f v t)
    (hv : HasDerivAt (fun r => V.U (s r) (f t)) w t) :
    HasDerivAt (fun r => V.U (s r) (f r)) (V.U (s t) v + w) t := by
  have ht : Tendsto s (𝓝[≠] t) (𝓝 (s t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hs
  have h := V.action_tendsto ht hf.tendsto_slope
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h.add hv.tendsto_slope).congr' (Eventually.of_forall fun r => ?_)
  change V.U (s r) (slope f t r) + slope (fun u => V.U (s u) (f t)) t r =
    slope (fun u => V.U (s u) (f u)) t r
  simp only [slope_def_module]
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← smul_add, sub_add_sub_cancel]

variable (h : Hbar) {A B : H →ₗ.[ℂ] H} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)

/-- Comparison on the Hilbert space with physical time, `A` interacting
and `B` the reference Hamiltonian. -/
abbrev compareAt (s : ℝ) : H →L[ℂ] H :=
  comparison (Dynamics.ofHamiltonian h A ha) (Dynamics.ofHamiltonian h B hb) s

/-- The interaction-picture derivative at one physical time, with the
domain requirement made explicit. -/
theorem compareAt_derivative (x : B.domain) (s : ℝ)
    (hx : Spectral.evolve B hb h s x ∈ A.domain) :
    HasDerivAt (fun r => compareAt h ha hb r x)
      ((Complex.I / (h.val : ℂ)) • Spectral.evolve A ha h (-s)
        (A ⟨_, hx⟩ - B ⟨_, Spectral.preserves_domain B hb h x s⟩)) s := by
  let y : A.domain := ⟨_, hx⟩
  let V := Dynamics.ofHamiltonian h A ha
  have hv : HasDerivAt (fun r => V.U (-r) (Spectral.evolve B hb h s x))
      ((Complex.I / (h.val : ℂ)) • Spectral.evolve A ha h (-s) (A y)) s := by
    have hd := Spectral.derivative A ha h y (-s)
    rw [Spectral.intertwines] at hd
    have hc := hd.scomp s (hasDerivAt_id' s).neg
    rw [neg_one_smul, neg_div, neg_smul, neg_neg] at hc
    exact hc
  have hd := V.action_derivative (s := fun r => -r)
    continuous_neg.continuousAt (Spectral.derivative B hb h x s) hv
  rw [map_smul, neg_div, neg_smul, neg_add_eq_sub] at hd
  rw [map_sub, smul_sub]
  exact hd

variable (d : Direction)

/-- The directed comparison trajectory for a single scattering state. -/
abbrev path (x : H) (t : ℝ) : H := compareAt h ha hb (d.time t) x

theorem path_continuous (x : H) : Continuous (path h ha hb d x) :=
  (Dynamics.ofHamiltonian h A ha).action_continuous d.continuous.neg
    ((Spectral.strong_continuity B hb h x).comp d.continuous)

/-- The factor `1/ℏ` is independent of the direction of time. -/
theorem path_speed (x : B.domain) (t : ℝ)
    (hx : Spectral.evolve B hb h (d.time t) x ∈ A.domain) :
    ‖deriv (path h ha hb d x) t‖ = (1 / h.val) *
      ‖A ⟨_, hx⟩ - B ⟨_, Spectral.preserves_domain B hb h x (d.time t)⟩‖ := by
  have hd := (compareAt_derivative h ha hb x _ hx).scomp t (d.derivative t)
  change ‖deriv ((fun r => compareAt h ha hb r x) ∘ d.time) t‖ = _
  rw [hd.deriv, norm_smul, Real.norm_eq_abs, d.abs_time, abs_one, one_mul, norm_smul,
    norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2,
    Spectral.norm_evolve]

/-- A majorant for Cook's integral on a tail, for a single reference
trajectory. The interaction need not be bounded on the Hilbert space. -/
def CookBound (x : B.domain) (a : ℝ) (g : ℝ → ℝ) : Prop :=
  IntegrableOn g (Ioi a) ∧ ∀ t ∈ Ioi a,
    ∃ hx : Spectral.evolve B hb h (d.time t) x ∈ A.domain,
      ‖A ⟨_, hx⟩ - B ⟨_, Spectral.preserves_domain B hb h x (d.time t)⟩‖ ≤ g t

namespace CookBound

variable {h ha hb d} {x : B.domain} {a : ℝ} {g : ℝ → ℝ}
variable (hc : CookBound (A := A) h hb d x a g)
include hc ha

theorem differentiable (t : ℝ) (ht : t ∈ Ioi a) :
    DifferentiableAt ℝ (path h ha hb d x) t := by
  obtain ⟨hx, _⟩ := hc.2 t ht
  exact ((compareAt_derivative h ha hb x _ hx).scomp t (d.derivative t)).differentiableAt

theorem speed_le (t : ℝ) (ht : t ∈ Ioi a) :
    ‖deriv (path h ha hb d x) t‖ ≤ 1 / h.val * g t := by
  obtain ⟨hx, hle⟩ := hc.2 t ht
  rw [path_speed h ha hb d x t hx]
  exact mul_le_mul_of_nonneg_left hle (one_div_pos.mpr h.2).le

theorem integrable_deriv : IntegrableOn (deriv (path h ha hb d x)) (Ioi a) := by
  refine (hc.1.const_mul (1 / h.val)).mono'
    (stronglyMeasurable_deriv _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hc.speed_le (ha := ha) t ht

/-- Cook convergence on a state satisfying the tail bound. -/
theorem converges : ∃ y, Tendsto (path h ha hb d x) atTop (𝓝 y) :=
  ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => (hc.differentiable (ha := ha) t ht).hasDerivAt) (hc.integrable_deriv (ha := ha))⟩

/-- Quantitative truncation error for the strong limit at any later
parameter `b`, with the physical factor `1/ℏ`. -/
theorem error_le {y : H} (hy : Tendsto (path h ha hb d x) atTop (𝓝 y))
    {b : ℝ} (hb' : a ≤ b) :
    ‖y - path h ha hb d x b‖ ≤ 1 / h.val * ∫ t in Ioi b, g t := by
  have hi := (hc.integrable_deriv (ha := ha)).mono_set (Ioi_subset_Ioi hb')
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    ((path_continuous h ha hb d x).continuousWithinAt (x := b))
    (fun t ht => (hc.differentiable (ha := ha) t (Ioi_subset_Ioi hb' ht)).hasDerivAt) hi hy
  rw [← he, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi.norm
    ((hc.1.mono_set (Ioi_subset_Ioi hb')).const_mul _) measurableSet_Ioi
    fun t ht => hc.speed_le (ha := ha) t (Ioi_subset_Ioi hb' ht))

end CookBound

/-- Cook's criterion. Integrability is required only on a total family.
The times and majorants may vary with the chosen reference vectors. -/
theorem cook (S : Set H) (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hc : ∀ x ∈ S, ∃ hx : x ∈ B.domain, ∃ a g, CookBound (A := A) h hb d ⟨x, hx⟩ a g) :
    Nonempty (WaveOperator (Dynamics.ofHamiltonian h A ha) (Dynamics.ofHamiltonian h B hb) d) := by
  apply WaveOperator.exists_of_dense_span S hdense
  intro x hx
  obtain ⟨hm, a, g, hg⟩ := hc x hx
  exact hg.converges (ha := ha)

end QM.WaveOperators
