module

public import QM.Boson.CoherentFlow
public import QM.Boson.Interference
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Port counting

For a mode i, the singleton spectral projector of its occupation
observable groups all configurations with the indicated count.
We specialize these Born probabilities to a two-mode interferometer.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*}

def modeEvent (i : ι) (k : ℕ) : Space ι →L[ℂ] Space ι :=
  Spectral.event (modeNumber i) (modeNumber_selfAdjoint i) {(k : ℝ)}

theorem modeEvent_projection (i : ι) (k : ℕ) : IsStarProjection (modeEvent i k) :=
  Spectral.event_projection _ _ _

theorem modeEvent_apply (i : ι) (k : ℕ) (x : Space ι) (n : Occupation ι) :
    modeEvent i k x n = if n i = k then x n else 0 := by
  have he := (energyBasis (fun n : Occupation ι => n i)).event_coefficient
    (measurableSet_singleton (k : ℝ)) x n
  change modeEvent i k x n = if (n i : ℝ) ∈ ({(k : ℝ)} : Set ℝ) then x n else 0 at he
  simpa only [Set.mem_singleton_iff, Nat.cast_inj] using he

variable [Fintype ι]

theorem modeEvent_ket (i : ι) (k : ℕ) (n : Occupation ι) :
    modeEvent i k (ket n) = if n i = k then ket n else 0 := by
  apply lp.ext
  funext m
  rw [modeEvent_apply]
  by_cases hn : n = m
  · subst m
    split <;> simp_all
  by_cases hi : n i = k <;> simp [hi, hn]

variable [DecidableEq ι]

theorem product_mode_count (i : ι) (k : ℕ) (x : Space ι) (p : ι → ℕ → ℝ)
    (hn : ∀ j l, 0 ≤ p j l) (hp : ∀ j, HasSum (p j) 1)
    (hx : ∀ n, ‖x n‖ ^ 2 = ∏ j, p j (n j)) :
    Projective.weight (modeEvent i k) x = p i k := by
  let f := fun l : ℕ => if l = k then (1 : ℝ) else 0
  have hf (l) : 0 ≤ f l := by unfold f; split <;> simp
  have hs : HasSum (fun l => f l * p i l) (p i k) := by
    refine (hasSum_ite_eq k (p i k)).congr_fun fun l => ?_
    by_cases he : l = k <;> simp [f, he]
  refine (norm_sq_hasSum (modeEvent i k x)).unique
    ((product_moment hn hp i hf hs).congr_fun fun n => ?_)
  rw [modeEvent_apply, ← hx]
  by_cases he : n i = k <;> simp [he, f]

/-- A counter for just one mode has the Poisson law of that mode's label. -/
theorem coherent_mode_poisson (i : ι) (k : ℕ) (α : ι → ℂ) :
    Projective.weight (modeEvent i k) (coherent α) = Coherent.poisson (α i) k :=
  product_mode_count i k _ (fun j => Coherent.poisson (α j))
    (fun _ => Coherent.poisson_nonneg _) (fun _ => Coherent.poisson_hasSum _)
    (coherent_poisson α)

namespace BeamSplitter

/-- A single counter with one particle detected has exactly the coincidence weight. -/
theorem left_single_probability (h : Hbar) (g t : ℝ) :
    Projective.weight (modeEvent 0 1) (evolve h g t (ket oneEach)) =
      Real.cos (2 * (g * t)) ^ 2 := by
  have hl : bothLeft 0 ≠ 1 := by norm_num [bothLeft]
  have hr : bothRight 0 ≠ 1 := by norm_num [bothRight, up, Pi.single_apply]
  have hm : oneEach 0 = 1 := by norm_num [oneEach, up, Pi.single_apply]
  rw [Projective.weight, pair_output]
  simp only [map_add, map_smul, modeEvent_ket, ite_eq_right hl, ite_eq_right hr,
    ite_eq_left hm, smul_zero, zero_add, add_zero, norm_smul, norm_ket, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem coherent_output (h : Hbar) (g t : ℝ) (α : Mode → ℂ) :
    evolve h g t (coherent α) = coherent (rotate (g * t) α) := by
  rw [evolve, evolve_coherent (hermitian h g), orbital]

theorem coherent_port (h : Hbar) (g t : ℝ) (α : Mode → ℂ) (i : Mode) (k : ℕ) :
    Projective.weight (modeEvent i k) (evolve h g t (coherent α)) =
      Coherent.poisson (rotate (g * t) α i) k := by
  rw [coherent_output, coherent_mode_poisson]

theorem equal_inputs (h : Hbar) {g t : ℝ} (hθ : g * t = Real.pi / 4) (z : ℂ) :
    evolve h g t (coherent ![z, z]) = coherent ![(Real.sqrt 2 : ℂ) * z, 0] := by
  rw [coherent_output, hθ]
  congr 1
  funext i
  fin_cases i <;> simp [rotate, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem opposite_inputs (h : Hbar) {g t : ℝ} (hθ : g * t = Real.pi / 4) (z : ℂ) :
    evolve h g t (coherent ![z, -z]) = coherent ![0, -(Real.sqrt 2 : ℂ) * z] := by
  rw [coherent_output, hθ]
  congr 1
  funext i
  fin_cases i <;> simp [rotate, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- With equal incident coherent fields the right counter sees vacuum with
certainty. The left count is Poisson with mean twice the input intensity. -/
theorem bright_dark (h : Hbar) {g t : ℝ} (hθ : g * t = Real.pi / 4) (z : ℂ) (k : ℕ) :
    Projective.weight (modeEvent 1 0) (evolve h g t (coherent ![z, z])) = 1 ∧
    Projective.weight (modeEvent 0 k) (evolve h g t (coherent ![z, z])) =
      Real.exp (-(2 * ‖z‖ ^ 2)) * ((2 * ‖z‖ ^ 2) ^ k / k.factorial) := by
  rw [equal_inputs h hθ, coherent_mode_poisson, coherent_mode_poisson]
  have he : Coherent.intensity ((Real.sqrt 2 : ℂ) * z) = 2 * ‖z‖ ^ 2 := by
    rw [Coherent.intensity, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]
  have hz : Coherent.intensity 0 = 0 := by simp [Coherent.intensity]
  simp [Coherent.poisson, hz, he]

end BeamSplitter

end QM.Boson
end
