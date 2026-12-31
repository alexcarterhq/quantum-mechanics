module

public import QM.SpeedLimit
public import QM.Spin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharpness of the orthogonalization bound

A spin prepared along positive Z and precessing about X travels at the
maximal projective speed for its energy spread. Both orientations work.
-/

@[expose] public section
noncomputable section
namespace QM.Spin

open scoped InnerProductSpace Real

variable (h : Hbar) (ω t : ℝ)

private theorem initial_inner (x : Space) : ⟪initial, x⟫_ℂ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, initial, RCLike.inner_apply]

theorem transverse_spread :
    Bounded.energySpread (hamiltonian h.val ω) initial = h.val * |ω| / 2 := by
  have hX : pauliX initial = down := by
    ext i
    fin_cases i <;> simp [pauliX, initial, down]
  have hd : ‖down‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, down]
  have hz : ⟪initial, down⟫_ℂ = 0 := by simp [initial_inner, down]
  rw [Bounded.energySpread, hamiltonian, smul_apply, hX, inner_smul_right, hz, mul_zero,
    Complex.zero_re, Complex.ofReal_zero, zero_smul, sub_zero, norm_smul, hd, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h.2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem transverse_overlap :
    ⟪initial, Bounded.evolve h (hamiltonian h.val ω) t initial⟫_ℂ =
      (Real.cos (ω * t / 2) : ℂ) := by
  rw [initial_inner, Bounded.evolve_eq_of_solution h (hamiltonian h.val ω) initial
    (ψ := psi ω) (fun s => hasDerivAt_psi h.val ω s h.2) (psi_zero ω) t, psi_fst]

/-- The geometric speed bound is an equality all the way to the first flip. -/
theorem speed_limit_saturated (ht : |ω * t| ≤ π) :
    h.val * Real.arccos ‖⟪initial, Bounded.evolve h (hamiltonian h.val ω) t initial⟫_ℂ‖ =
      Bounded.energySpread (hamiltonian h.val ω) initial * |t| := by
  have hhalf : |ω * t / 2| ≤ π / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ht (by norm_num)
  have hc : 0 ≤ Real.cos |ω * t / 2| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, abs_nonneg (ω * t / 2)], hhalf⟩
  rw [transverse_overlap, Complex.norm_real, Real.norm_eq_abs, ← Real.cos_abs,
    abs_of_nonneg hc, Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos]),
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), transverse_spread]
  ring

/-- No smaller absolute rotation angle sends the state to an orthogonal ray. -/
theorem earliest_flip :
    (∀ s, ⟪initial, Bounded.evolve h (hamiltonian h.val ω) s initial⟫_ℂ = 0 → π ≤ |ω * s|) ∧
    (|ω * t| = π → ⟪initial, Bounded.evolve h (hamiltonian h.val ω) t initial⟫_ℂ = 0) := by
  constructor
  · intro s hs
    have hb := Bounded.orthogonalization h _ (isSelfAdjoint_hamiltonian h.val ω) norm_initial hs
    rw [transverse_spread] at hb
    rw [abs_mul]
    apply le_of_mul_le_mul_left _ h.2
    linarith
  intro ht
  rw [transverse_overlap, ← Real.cos_abs, abs_div, ht, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.cos_pi_div_two, Complex.ofReal_zero]

end QM.Spin
