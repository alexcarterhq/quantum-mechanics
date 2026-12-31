module

public import QM.SpeedLimit
public import QM.Energy
import Mathlib.Tactic.Ring

/-!
# Energy variance and the speed of a state in an unbounded Hamiltonian

Only the initial vector needs to lie in the Hamiltonian domain. There is
no assumption that a measured projection preserves this domain and no
application of the squared Hamiltonian to the vector.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open MeasureTheory
open scoped InnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint T) (h : Hbar)

/-- The standard deviation computed directly from the energy distribution. -/
def energySpread (x : T.domain) (hx : ‖(x : H)‖ = 1) : ℝ :=
  let μ := (energyLaw T sa x hx : Measure ℝ)
  √(∫ r, (r - ∫ u, u ∂μ) ^ 2 ∂μ)

theorem energySpread_eq (x : T.domain) (hx : ‖(x : H)‖ = 1) :
    energySpread T sa x hx = ‖T x - ((⟪(x : H), T x⟫_ℂ).re : ℂ) • (x : H)‖ := by
  unfold energySpread
  dsimp only
  rw [variance T sa x hx, Real.sqrt_sq (norm_nonneg _)]

theorem centered_velocity (x : T.domain) (E t : ℝ) :
    ‖deriv (fun r => evolve T sa h r (x : H)) t -
      (-Complex.I / (h.val : ℂ) * E) • evolve T sa h t (x : H)‖ =
      ‖T x - (E : ℂ) • (x : H)‖ / h.val := by
  rw [(derivative T sa h x t).deriv, intertwines T sa h x t, mul_smul,
    ← smul_sub, ← map_smul, ← map_sub, norm_smul, norm_evolve T sa h,
    norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2]
  ring

/-- The Mandelstam–Tamm inequality for a self-adjoint generator on its domain. -/
theorem mandelstam_tamm (x : T.domain) (hx : ‖(x : H)‖ = 1) (s t : ℝ) :
    h.val * Real.arccos ‖⟪evolve T sa h s (x : H), evolve T sa h t (x : H)⟫_ℂ‖ ≤
      energySpread T sa x hx * |t - s| := by
  have hk : 0 ≤ energySpread T sa x hx / h.val := div_nonneg (Real.sqrt_nonneg _) h.2.le
  have hangle := SpeedLimit.ray_angle (ψ := fun r => evolve T sa h r (x : H))
    (fun r => (derivative T sa h x r).differentiableAt)
    (fun r => (norm_evolve T sa h r x).trans hx) hk
    (fun r => ⟨_, ((centered_velocity T sa h x (⟪(x : H), T x⟫_ℂ).re r).trans
      (congrArg (fun a => a / h.val) (energySpread_eq T sa x hx).symm)).le⟩) s t
  rw [div_mul_eq_mul_div] at hangle
  rw [mul_comm h.val]
  exact (le_div_iff₀ h.2).mp hangle

theorem orthogonalization (x : T.domain) (hx : ‖(x : H)‖ = 1) {t : ℝ}
    (ho : ⟪(x : H), evolve T sa h t (x : H)⟫_ℂ = 0) :
    h.val * (π / 2) ≤ energySpread T sa x hx * |t| := by
  have hm := mandelstam_tamm T sa h x hx 0 t
  rw [evolve_zero, one_apply_eq_self, ho, norm_zero, Real.arccos_zero, sub_zero] at hm
  exact hm

theorem survival (x : T.domain) (hx : ‖(x : H)‖ = 1) (t : ℝ)
    (ht : energySpread T sa x hx / h.val * |t| ≤ π / 2) :
    Real.cos (energySpread T sa x hx / h.val * |t|) ^ 2 ≤
      ‖⟪(x : H), evolve T sa h t (x : H)⟫_ℂ‖ ^ 2 := by
  have hk : 0 ≤ energySpread T sa x hx / h.val := div_nonneg (Real.sqrt_nonneg _) h.2.le
  have hm := SpeedLimit.survival (ψ := fun r => evolve T sa h r (x : H))
    (fun r => (derivative T sa h x r).differentiableAt)
    (fun r => (norm_evolve T sa h r x).trans hx) hk
    (fun r => ⟨_, ((centered_velocity T sa h x (⟪(x : H), T x⟫_ℂ).re r).trans
      (congrArg (fun a => a / h.val) (energySpread_eq T sa x hx).symm)).le⟩) 0 t
    (by rwa [sub_zero])
  rwa [evolve_zero, one_apply_eq_self, sub_zero] at hm

end QM.Spectral
