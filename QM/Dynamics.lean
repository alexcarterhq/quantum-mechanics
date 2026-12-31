module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dynamics of a closed system with a bounded, time-independent Hamiltonian

All time parameters and ħ are real. We use the convention that the inner product
is linear in its second argument. The dynamical postulate identifies solutions
of the Schrödinger equation with physical trajectories. The existence, uniqueness
and conservation results below are mathematical consequences.

The construction does not assume finite dimension. It does require an everywhere
defined bounded generator. For unbounded generators see `QM.Spectral`.
-/

@[expose] public section
noncomputable section
namespace QM

/-- The reduced Planck constant, kept symbolic so units are a choice of model. -/
abbrev Hbar := {h : ℝ // 0 < h}

namespace Bounded

open scoped InnerProductSpace
open NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The RHS of the first-order equation, as a complex-linear operator. -/
def generator (h : Hbar) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (-Complex.I / (h.val : ℂ)) • A

/-- Strong solutions for all real times, in the Schrödinger picture. -/
def IsSolution (h : Hbar) (A : H →L[ℂ] H) (ψ : ℝ → H) : Prop :=
  ∀ t, HasDerivAt ψ (generator h A (ψ t)) t

/-- The operator exponential for a constant Hamiltonian. -/
def evolve (h : Hbar) (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  exp (t • generator h A)

variable (h : Hbar) (A : H →L[ℂ] H)

omit [CompleteSpace H] in
@[simp] theorem evolve_zero : evolve h A 0 = 1 := by
  simp [evolve]

theorem evolve_add (t s : ℝ) :
    evolve h A (t + s) = evolve h A t * evolve h A s := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  unfold evolve
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl (generator h A)).smul_left t).smul_right s)

theorem evolve_undo (t : ℝ) (x : H) : evolve h A (-t) (evolve h A t x) = x := by
  change (evolve h A (-t) * evolve h A t) x = x
  rw [← evolve_add, neg_add_cancel, evolve_zero]
  rfl

theorem evolve_solves (x : H) : IsSolution h A (fun t => evolve h A t x) := by
  intro t
  let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (generator h A) t)

omit [CompleteSpace H] in
/-- The familiar form iħ ψ'(t) = A ψ(t). -/
theorem schrodinger {ψ : ℝ → H} (hψ : IsSolution h A ψ) (t : ℝ) :
    (Complex.I * (h.val : ℂ)) • deriv ψ t = A (ψ t) := by
  have hn : (h.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.ne'
  have hc : Complex.I * (h.val : ℂ) * (-Complex.I / (h.val : ℂ)) = 1 := by
    field_simp
    simp
  rw [(hψ t).deriv, generator, smul_apply, smul_smul, hc, one_smul]

omit [CompleteSpace H] in
/-- The bounded linear vector field is globally Lipschitz. -/
theorem solution_unique {ψ φ : ℝ → H} (hψ : IsSolution h A ψ) (hφ : IsSolution h A φ)
    (t₀ : ℝ) (heq : ψ t₀ = φ t₀) : ψ = φ :=
  ODE_solution_unique_univ (v := fun _ => ⇑(generator h A)) (s := fun _ => Set.univ)
    (fun _ => (generator h A).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hψ t, Set.mem_univ _⟩) (fun t => ⟨hφ t, Set.mem_univ _⟩) heq

/-- To identify a proposed closed form, only the differential equation and initial
condition have to be checked. -/
theorem evolve_eq_of_solution (x : H) {ψ : ℝ → H} (hψ : IsSolution h A ψ)
    (h₀ : ψ 0 = x) (t : ℝ) : evolve h A t x = ψ t := by
  exact congrFun (solution_unique h A (evolve_solves h A x) hψ 0
    (by rw [evolve_zero, h₀]; rfl)) t

theorem existsUnique_solution (x : H) :
    ∃! ψ : ℝ → H, IsSolution h A ψ ∧ ψ 0 = x := by
  refine ⟨fun t => evolve h A t x, ⟨evolve_solves h A x, ?_⟩, ?_⟩
  · simp [evolve_zero]
  · intro ψ hψ
    exact funext fun t => (evolve_eq_of_solution h A x hψ.1 hψ.2 t).symm

theorem star_generator (hA : IsSelfAdjoint A) : star (generator h A) = -generator h A := by
  unfold generator
  suffices hs : star (-Complex.I / (h.val : ℂ)) = -(-Complex.I / (h.val : ℂ)) by
    rw [star_smul, hs, hA.star_eq, neg_smul]
  simp [neg_div]

theorem star_evolve (hA : IsSelfAdjoint A) (t : ℝ) :
    star (evolve h A t) = evolve h A (-t) := by
  unfold evolve
  rw [star_exp, star_smul, star_trivial, star_generator h A hA, smul_neg, neg_smul]

theorem unitary_evolve (hA : IsSelfAdjoint A) (t : ℝ) :
    evolve h A t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, star_evolve h A hA, ← evolve_add, ← evolve_add]
  simp

theorem norm_evolve (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    ‖evolve h A t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (unitary_evolve h A hA t) x

theorem inner_evolve (hA : IsSelfAdjoint A) (t : ℝ) (x y : H) :
    ⟪evolve h A t x, evolve h A t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary (unitary_evolve h A hA t) x y

/-- Pull a measured operator back to time zero. The adjoint is on the left. -/
def heisenberg (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  star (evolve h A t) * B * evolve h A t

theorem pictures_agree (B : H →L[ℂ] H) (t : ℝ) (x : H) :
    ⟪x, heisenberg h A B t x⟫_ℂ = ⟪evolve h A t x, B (evolve h A t x)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (evolve h A t) x (B (evolve h A t x))

/-- An observable commuting with the Hamiltonian is conserved in every state. -/
theorem conserved (hA : IsSelfAdjoint A) {B : H →L[ℂ] H} (hB : Commute B A)
    (t : ℝ) : heisenberg h A B t = B := by
  have hc : Commute B (evolve h A t) :=
    ((hB.smul_right (-Complex.I / (h.val : ℂ))).smul_right t).exp_right
  rw [heisenberg, mul_assoc, hc.eq, ← mul_assoc,
    Unitary.star_mul_self_of_mem (unitary_evolve h A hA t), one_mul]

theorem energy_conserved (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    ⟪evolve h A t x, A (evolve h A t x)⟫_ℂ = ⟪x, A x⟫_ℂ := by
  rw [← pictures_agree, conserved h A hA (Commute.refl A)]

end Bounded
end QM
