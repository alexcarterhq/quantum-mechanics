module

public import QM.Zeno.Dynamics
public import QM.Spin.Rotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zeno suppression for a driven two-level ensemble

All measurement records contribute to the final level population. This is
a different question from the probability of staying in the initial level
at every readout. See Itano, arXiv:quant-ph/0612187, ideal short pulse model.
-/

@[expose] public section
noncomputable section
namespace QM.Spin

open Filter
open scoped Topology Real

theorem transverse_rotation (h : Hbar) (ω t : ℝ) :
    Bounded.evolve h (hamiltonian h.val ω) t = rotation pauliX (ω * t) := by
  ext v : 1
  apply Bounded.evolve_eq_of_solution h (hamiltonian h.val ω) v
    (ψ := fun r => rotation pauliX (ω * r) v)
  · exact fun r => hasDerivAt_rotation_apply pauliX_sq h.val ω r h.2 v
  · simp

/-- For each unread measurement add the two unnormalized branches.
At the end measure the population in the negative Z output. -/
def population (θ : ℝ) : ℕ → Space → ℝ
  | 0, v => prob zMinus v
  | n + 1, v =>
    let y := rotation pauliX θ v
    population θ n ((1 - zMinus) y) + population θ n (zMinus y)

theorem population_nonneg (θ : ℝ) (n : ℕ) (v : Space) : 0 ≤ population θ n v := by
  induction n generalizing v with
  | zero => exact sq_nonneg _
  | succ n ih => exact add_nonneg (ih _) (ih _)

theorem population_smul (θ : ℝ) (n : ℕ) (z : ℂ) (v : Space) :
    population θ n (z • v) = ‖z‖ ^ 2 * population θ n v := by
  induction n generalizing v with
  | zero => simp only [population, prob, map_smul, norm_smul, mul_pow]
  | succ n ih => simp only [population, map_smul, ih, mul_add]

theorem branches (v : Space) :
    (1 - zMinus) v = v 0 • initial ∧ zMinus v = v 1 • down := by
  constructor <;> ext i <;> fin_cases i <;> simp [initial, down]

theorem population_step (θ : ℝ) (n : ℕ) (v : Space) :
    population θ (n + 1) v =
      ‖rotation pauliX θ v 0‖ ^ 2 * population θ n initial +
      ‖rotation pauliX θ v 1‖ ^ 2 * population θ n down := by
  rw [population]
  dsimp only
  rw [(branches _).1, (branches _).2, population_smul, population_smul]

private theorem rotated_weights (θ : ℝ) :
    ‖rotation pauliX θ initial 0‖ ^ 2 = Real.cos (θ / 2) ^ 2 ∧
    ‖rotation pauliX θ initial 1‖ ^ 2 = Real.sin (θ / 2) ^ 2 ∧
    ‖rotation pauliX θ down 0‖ ^ 2 = Real.sin (θ / 2) ^ 2 ∧
    ‖rotation pauliX θ down 1‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
  simp [rotation_apply, initial, down, pauliX, -Complex.ofReal_sin, -Complex.ofReal_cos,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Diagonalization of the symmetric two-state transition matrix. -/
theorem populations (θ : ℝ) (n : ℕ) :
    population θ n initial = (1 - Real.cos θ ^ n) / 2 ∧
    population θ n down = (1 + Real.cos θ ^ n) / 2 := by
  induction n with
  | zero => norm_num [population, prob_zMinus_apply, initial, down]
  | succ n ih =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := rotated_weights θ
    have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      simpa only [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul' (θ / 2)
    have ht := Real.cos_sq_add_sin_sq (θ / 2)
    rw [population_step, population_step θ n down, ih.1, ih.2, h₀, h₁, h₂, h₃,
      pow_succ (Real.cos θ) n]
    have step := congrArg (fun x : ℝ => Real.cos θ ^ n * x) hc
    constructor <;> linarith

/-- The last negative-Z reading, summing over all earlier records. -/
def finalDown (ω t : ℝ) (n : ℕ) : ℝ := population (ω * (t / n)) n initial

theorem finalDown_formula (ω t : ℝ) (n : ℕ) :
    finalDown ω t n = (1 - Real.cos (ω * (t / n)) ^ n) / 2 :=
  (populations _ _).1

/-- The ideal-pulse formula for a π pulse. -/
theorem itano_formula (ω t : ℝ) (hπ : ω * t = π) (n : ℕ) :
    finalDown ω t n = (1 - Real.cos (π / n) ^ n) / 2 := by
  rw [finalDown_formula, ← mul_div_assoc, hπ]

private theorem population_le_loss (θ : ℝ) (n : ℕ) :
    population θ n initial ≤ 1 - (Real.cos (θ / 2) ^ 2) ^ n := by
  induction n with
  | zero => simp [population, initial_outcomes.1]
  | succ n ih =>
    have hdown : population θ n down ≤ 1 := by
      have hp := population_nonneg θ n initial
      rw [(populations _ _).1] at hp
      rw [(populations _ _).2]
      linarith
    obtain ⟨h₀,h₁,_⟩ := rotated_weights θ
    rw [population_step, h₀, h₁, pow_succ (Real.cos (θ / 2) ^ 2) n]
    linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg (Real.cos (θ / 2))),
      mul_le_mul_of_nonneg_left hdown (sq_nonneg (Real.sin (θ / 2))),
      Real.cos_sq_add_sin_sq (θ / 2)]

theorem finalDown_le (h : Hbar) (ω t : ℝ) (n : ℕ) :
    finalDown ω t n ≤ 1 - monitored h ω t n := by
  rw [monitored_formula]
  exact population_le_loss _ _

theorem finalDown_bound (ω t : ℝ) {n : ℕ} (hn : 0 < n) :
    finalDown ω t n ≤ (ω * t / 2) ^ 2 / n :=
  (finalDown_le ⟨1, one_pos⟩ ω t n).trans (monitored_failure _ _ _ hn)

theorem finalDown_limit (ω t : ℝ) :
    Tendsto (finalDown ω t) atTop (𝓝 0) := by
  have hv : Tendsto (fun n : ℕ => (ω * t / 2) ^ 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun n => population_nonneg _ _ _) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using finalDown_bound ω t hn)

/-- At two tests a history can leave the initial ray and return. -/
theorem two_pulses (h : Hbar) (ω t : ℝ) (hπ : ω * t = π) :
    monitored h ω t 2 = 1 / 4 ∧ finalDown ω t 2 = 1 / 2 := by
  rw [monitored_formula, ← mul_div_assoc, hπ, itano_formula ω t hπ]
  norm_num [show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four, div_pow, Real.sq_sqrt]

end QM.Spin
