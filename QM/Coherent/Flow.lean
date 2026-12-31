module

public import QM.Coherent.State
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary evolution of a countable system of energy levels

Each mode accumulates a phase determined by its angular frequency. A summable
majorant lets the derivative pass from coordinates to the Hilbert-space norm.
-/

@[expose] public section
noncomputable section
namespace QM.Coherent

open Filter Set
open scoped lp Topology
open Complex (I)

/-- An ℓ² dominated-convergence criterion. No condition on the filter's countability
is needed for the series version of dominated convergence. -/
theorem tendsto_dominated {ι : Type*} {l : Filter ι} {F : ι → Space} {x : Space}
    (b : Space) (hle : ∀ᶠ i in l, ∀ n, ‖F i n‖ ≤ ‖b n‖)
    (ht : ∀ n, Tendsto (fun i => F i n) l (𝓝 (x n))) :
    Tendsto F l (𝓝 x) := by
  have hd : Tendsto (fun i => ∑' n, ‖F i n - x n‖ ^ 2) l (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun i n => ‖F i n - x n‖ ^ 2) (g := fun _ => (0 : ℝ))
      (((norm_sq_hasSum b).summable.add (norm_sq_hasSum x).summable).mul_left 2) ?_ ?_
    · intro n
      simpa using ((ht n).sub_const (x n)).norm.pow 2
    · filter_upwards [hle] with i hi
      intro n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add_left (hi n) ‖x n‖)) 2).trans ?_
      nlinarith [sq_nonneg (‖b n‖ - ‖x n‖)]
  have hs := hd.sqrt
  rw [tsum_zero, Real.sqrt_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hs.congr' (Eventually.of_forall fun i => ?_)
  change Real.sqrt (∑' n, ‖(F i - x) n‖ ^ 2) = ‖F i - x‖
  rw [(norm_sq_hasSum (F i - x)).tsum_eq, Real.sqrt_sq (norm_nonneg _)]

def phase (ν t : ℝ) : ℂ := Complex.exp ((-I * ν) * t)

@[simp] theorem phase_zero (ν : ℝ) : phase ν 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (ν t : ℝ) : ‖phase ν t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem phase_add (ν t s : ℝ) : phase ν (t + s) = phase ν t * phase ν s := by
  rw [phase, phase, phase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_hasDerivAt (ν t : ℝ) :
    HasDerivAt (phase ν) (phase ν t * (-I * ν)) t := by
  unfold phase
  simpa only [Complex.ofReal_one, mul_one] using
    ((hasDerivAt_id' t).ofReal_comp.const_mul (-I * ν)).cexp

variable (f : ℕ → ℝ)

def flow (t : ℝ) (v : Space) : Space :=
  ⟨fun n => phase (f n) t * v n, by
    rw [mem_two_iff]
    simpa only [norm_mul, norm_phase, one_mul] using (norm_sq_hasSum v).summable⟩

theorem flow_apply (t : ℝ) (v : Space) (n : ℕ) : flow f t v n = phase (f n) t * v n := rfl

@[simp] theorem norm_flow_apply (t : ℝ) (v : Space) (n : ℕ) :
    ‖flow f t v n‖ = ‖v n‖ := by rw [flow_apply, norm_mul, norm_phase, one_mul]

@[simp] theorem norm_flow (t : ℝ) (v : Space) : ‖flow f t v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (norm_sq_hasSum (flow f t v)).unique
  simpa only [norm_flow_apply] using norm_sq_hasSum v

@[simp] theorem flow_zero (v : Space) : flow f 0 v = v := by
  apply lp.ext
  funext n
  rw [flow_apply, phase_zero, one_mul]

theorem flow_add (t s : ℝ) (v : Space) : flow f (t + s) v = flow f t (flow f s v) := by
  apply lp.ext
  funext n
  rw [flow_apply, phase_add, mul_assoc, flow_apply, flow_apply]

/-- The propagator as a surjective complex-linear isometry. -/
def unitary (t : ℝ) : Space ≃ₗᵢ[ℂ] Space where
  toFun := flow f t
  invFun := flow f (-t)
  left_inv v := by rw [← flow_add, neg_add_cancel, flow_zero]
  right_inv v := by rw [← flow_add, add_neg_cancel, flow_zero]
  map_add' u v := by
    apply lp.ext
    funext n
    exact mul_add (phase (f n) t) (u n) (v n)
  map_smul' c v := by
    apply lp.ext
    funext n
    exact mul_left_comm (phase (f n) t) c (v n)
  norm_map' := norm_flow f t

theorem flow_continuous (v : Space) : Continuous (fun t => flow f t v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_dominated v (Eventually.of_forall fun s n => (norm_flow_apply f s v n).le) ?_
  intro n
  exact ((phase_hasDerivAt (f n) t).continuousAt.mul_const (v n)).tendsto

/-- Formal derivative at time zero, before testing domain membership. -/
def velocity (v : Space) (n : ℕ) : ℂ := (-I * f n) * v n

theorem flow_mode_deriv (v : Space) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => flow f s v n) (phase (f n) t * velocity f v n) t := by
  refine ((phase_hasDerivAt (f n) t).mul_const (v n)).congr_deriv ?_
  rw [velocity, mul_assoc]

theorem slope_bound (v : Space) (t u : ℝ) (hu : u ≠ t) (n : ℕ) :
    ‖slope (fun s => flow f s v n) t u‖ ≤ ‖velocity f v n‖ := by
  have h : ‖flow f u v n - flow f t v n‖ ≤ ‖velocity f v n‖ * ‖u - t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => flow f s v n) (f' := fun s => phase (f n) s * velocity f v n)
      (fun s _ => (flow_mode_deriv f v s n).hasDerivWithinAt)
      (fun s _ => by rw [norm_mul, norm_phase, one_mul])
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ t) (mem_univ u)
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu))]
  exact h.trans_eq (mul_comm _ _)

/-- Strong Schrödinger derivative for every vector in the weighted domain. -/
theorem flow_hasDerivAt (v : Space) (hv : Memℓp (velocity f v) 2) (t : ℝ) :
    HasDerivAt (fun s => flow f s v) (flow f t ⟨velocity f v, hv⟩) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_dominated ⟨velocity f v, hv⟩ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun n => slope_bound f v t u hu n
  · intro n
    exact (flow_mode_deriv f v t n).tendsto_slope

/-- The domain condition is necessary too. Each continuous coordinate
functional must take the strong derivative to the corresponding scalar derivative. -/
theorem flow_differentiableAt_iff (v : Space) (t : ℝ) :
    DifferentiableAt ℝ (fun s => flow f s v) t ↔ Memℓp (velocity f v) 2 := by
  constructor
  · intro h
    let d := deriv (fun s => flow f s v) t
    have he (n : ℕ) : d n = phase (f n) t * velocity f v n := by
      let ev := lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 n
      have hd : HasDerivAt (fun s => flow f s v n) (d n) t :=
        ev.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
      exact hd.unique (flow_mode_deriv f v t n)
    rw [mem_two_iff]
    simpa only [he, norm_mul, norm_phase, one_mul] using (norm_sq_hasSum d).summable
  · intro hv
    exact (flow_hasDerivAt f v hv t).differentiableAt

/-- Even coordinatewise solutions with a common initial state are unique. -/
theorem flow_unique (v : Space) {ψ : ℝ → Space} (h₀ : ψ 0 = v)
    (hψ : ∀ t n, HasDerivAt (fun s => ψ s n) ((-I * f n) * ψ t n) t) (t : ℝ) :
    ψ t = flow f t v := by
  apply lp.ext
  funext n
  let g := fun s => phase (-(f n)) s * ψ s n
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    refine ((phase_hasDerivAt (-(f n)) s).mul (hψ s n)).congr_deriv ?_
    rw [Complex.ofReal_neg]
    ring
  have h : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ => 0)
      (fun s _ => (hg s).hasDerivWithinAt) (fun s _ => by simp)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ 0) (mem_univ t)
  rw [zero_mul] at h
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hp : phase (f n) t * phase (-(f n)) t = 1 := by
    rw [phase, phase, ← Complex.exp_add, Complex.ofReal_neg,
      show (-I * f n) * t + (-I * -(f n : ℂ)) * t = 0 by ring, Complex.exp_zero]
  calc
    _ = phase (f n) t * g t := by unfold g; rw [← mul_assoc, hp, one_mul]
    _ = _ := by rw [he, flow_apply]; simp [g, h₀]

end QM.Coherent
end
