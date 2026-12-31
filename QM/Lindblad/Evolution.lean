module

public import QM.Lindblad.Step

/-!
# Exponential solution and conservation of trace

The real-time solution exists in both directions on the matrix space.
Only nonnegative times are used for physical channels.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

private theorem scaled_add {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (D : E) (t s : ℝ) : exp ((t+s) • D) = exp (t • D) * exp (s • D) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ _
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl D).smul_left t).smul_right s)

private theorem exponential_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E →L[ℂ] E) (X : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • D) X) (D (exp (t • D) X)) t := by
  let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E X).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' D t)

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

def flow (t : ℝ) : Super d := exp (t • M.generator)

theorem flow_zero : M.flow 0 = 1 := by
  have h : (0 : ℝ) • M.generator = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [smul_apply, zero_smul]
    rfl
  rw [flow, h, exp_zero]

theorem flow_add (t s : ℝ) : M.flow (t+s) = M.flow t * M.flow s := by
  exact scaled_add M.generator t s

theorem flow_derivative (t : ℝ) : HasDerivAt M.flow (M.generator * M.flow t) t :=
  hasDerivAt_exp_smul_const' M.generator t

/-- The master equation on the complex matrix space. -/
def IsSolution (ρ : ℝ → Mat d) : Prop := ∀ t, HasDerivAt ρ (M.generator (ρ t)) t

theorem master_equation (X : Mat d) : M.IsSolution (fun t => M.flow t X) := by
  intro t
  exact exponential_ode M.generator X t

theorem solution_unique {ρ σ : ℝ → Mat d} (hρ : M.IsSolution ρ)
    (hσ : M.IsSolution σ) (t₀ : ℝ) (h₀ : ρ t₀ = σ t₀) : ρ = σ :=
  ODE_solution_unique_univ (v := fun _ => ⇑M.generator) (s := fun _ => Set.univ)
    (fun _ => M.generator.lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hρ t, Set.mem_univ _⟩) (fun t => ⟨hσ t, Set.mem_univ _⟩) h₀

theorem flow_eq {ρ : ℝ → Mat d} {X : Mat d}
    (hρ : M.IsSolution ρ) (h₀ : ρ 0 = X) (t : ℝ) : M.flow t X = ρ t :=
  congrFun (M.solution_unique (M.master_equation X) hρ 0 (by rw [M.flow_zero, h₀]; rfl)) t

theorem existsUnique_solution (X : Mat d) : ∃! ρ, M.IsSolution ρ ∧ ρ 0 = X := by
  refine ⟨fun t => M.flow t X, ⟨M.master_equation X, ?_⟩, ?_⟩
  · simp [M.flow_zero]
  intro ρ hρ
  exact funext fun t => (M.flow_eq hρ.1 hρ.2 t).symm

theorem trace_constant (X : Mat d) (t : ℝ) :
    HasDerivAt (fun s => (M.flow s X).trace) 0 t := by
  let tr := (Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ
  have h := tr.hasFDerivAt.comp_hasDerivAt t (M.master_equation X t)
  change HasDerivAt (fun s => (M.flow s X).trace) (M.generator (M.flow t X)).trace t at h
  rw [generator_trace] at h
  exact h

theorem flow_trace (t : ℝ) (X : Mat d) : (M.flow t X).trace = X.trace := by
  have hc := is_const_of_deriv_eq_zero
    (fun s => (M.trace_constant X s).differentiableAt)
    (fun s => (M.trace_constant X s).deriv) t 0
  rw [M.flow_zero] at hc
  exact hc

theorem flow_tp (t : ℝ) : TP (M.flow t) := M.flow_trace t

/-- The n-fold product of short steps converges in operator norm.
The step itself need not preserve trace at finite n. -/
theorem step_limit (t : ℝ) :
    Tendsto (fun n : ℕ => M.step (t/n) ^ n) atTop (𝓝 (M.flow t)) := by
  have h := product_limit (F := fun s => M.step (t*s)) (D := t • M.generator)
    (by rw [mul_zero, M.step_zero]) (M.scaled_step_derivative t)
  simpa only [div_eq_mul_inv, flow] using h

theorem flow_cp {t : ℝ} (ht : 0 ≤ t) : CP (M.flow t) := by
  exact cp_exponential (F := fun s => M.step (t*s)) (D := t • M.generator)
    (by rw [mul_zero, M.step_zero]) (M.scaled_step_derivative t)
    (fun _ hs => M.step_cp (mul_nonneg ht hs))

end Model

end QM.Lindblad
end
