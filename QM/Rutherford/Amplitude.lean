module

public import QM.Rutherford.BoundaryValue
import Mathlib.Tactic.FieldSimp

/-!
# The stationary Coulomb amplitude as an angular functional
-/

@[expose] public section
noncomputable section
namespace QM.Rutherford

open scoped ComplexConjugate

open MeasureTheory Complex Filter
open scoped Topology

/-- The regularized scattering amplitude on angular tests. Its use below is
restricted to functions with integrable subtracted kernel. The subtracted
identity is the unscattered beam. -/
def action (ρ η : ℝ) (p : ℂ → ℂ) : ℂ :=
  (partialS η 0 * finitePart (-I * η) p - p 0) / (2 * I * ρ)

/-- Angular moments with measure du, u = (1−cos θ)/2. With measure
d(cos θ) the moment has an additional factor of two. -/
theorem action_angular (ρ η : ℝ) (l : ℕ) :
    action ρ η (angular l) = (partialS η l - 1) / (2 * I * ρ) := by
  rw [action,finitePart_angular (by simp : 0 ≤ (-I * (η : ℂ)).re),phase_moment,angular_forward]

theorem action_boundary (ρ η : ℝ) (l : ℕ) :
    Tendsto (fun ε : ℝ =>
      let s := (ε : ℂ) - I * η
      (partialS η 0 * (s * (∫ u : ℝ in 0..1, (u : ℂ)^(s-1) * angular l u)) - 1) /
        (2 * I * ρ)) (𝓝[>] 0) (𝓝 (action ρ η (angular l))) := by
  rw [action_angular]
  exact ((moment_boundary η l).sub_const 1).div_const _

/-- The ordinary function away from u = 0. The formula is used for
positive ρ and positive u only. -/
def amplitude (ρ η u : ℝ) : ℂ :=
  (partialS η 0 * (-I * η) / (2 * I * ρ)) * (u : ℂ) ^ (-I * η - 1)

/-- Distributional forward term plus the integral with subtraction. -/
theorem action_split (ρ η : ℝ) (p : ℂ → ℂ) :
    action ρ η p = ((partialS η 0 - 1) * p 0) / (2 * I * ρ) +
      ∫ u : ℝ in 0..1, amplitude ρ η u * (p u - p 0) := by
  unfold action finitePart amplitude
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem off_forward (ρ η : ℝ) {p : ℂ → ℂ} (hp : p 0 = 0) :
    action ρ η p = ∫ u : ℝ in 0..1, amplitude ρ η u * p u := by
  rw [action_split]
  simp only [hp,mul_zero,zero_div,sub_zero,zero_add]

theorem amplitude_integrable (ρ η : ℝ) (l : ℕ) :
    IntervalIntegrable (fun u : ℝ => amplitude ρ η u * (angular l u - angular l 0))
      volume 0 1 := by
  unfold amplitude
  simp only [mul_assoc]
  exact (subtracted_integrable (s := -I * η) (by simp) l).const_mul _

/-- The usual nonforward scattering amplitude with its phase intact. -/
theorem amplitude_eq {ρ : ℝ} (hr : 0 < ρ) (η : ℝ) {u : ℝ} (hu : 0 < u) :
    amplitude ρ η u =
      -(η : ℂ) / (2 * ρ * (u : ℂ)) * partialS η 0 * (u : ℂ)^(-I * η) := by
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have hu' := ofReal_ne_zero.mpr hu.ne'
  rw [amplitude,cpow_sub _ _ hu',cpow_one]
  field_simp [I_ne_zero]

end QM.Rutherford
