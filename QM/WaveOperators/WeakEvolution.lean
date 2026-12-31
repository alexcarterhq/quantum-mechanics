module

public import QM.WaveOperators.Perturbation
import Mathlib.Tactic.FieldSimp

/-!
# Weak Schrödinger evolution from arbitrary Hilbert vectors

Test the equation on the domain of any essentially self-adjoint core.
A continuous trajectory satisfying those scalar equations is unique.
Integrating in time yields a vector in the adjoint domain. For zero
initial data the time integral is a strong solution, so strong uniqueness
implies weak uniqueness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace QM.WaveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weak equation places all domain conditions on the test vectors.
Continuity of the trajectory is in the Hilbert norm. -/
structure WeakSolution (h : Hbar) (T : H →ₗ.[ℂ] H) (ψ : ℝ → H) : Prop where
  continuous : Continuous ψ
  derivative : ∀ (x : T.domain) (t : ℝ),
    HasDerivAt (fun s => ⟪(x : H), ψ s⟫_ℂ)
      ((-Complex.I / (h.val : ℂ)) * ⟪T x, ψ t⟫_ℂ) t

namespace WeakSolution

variable {h : Hbar} {T A : H →ₗ.[ℂ] H} {ψ φ : ℝ → H}

theorem sub (hψ : WeakSolution h T ψ) (hφ : WeakSolution h T φ) :
    WeakSolution h T (fun t => ψ t - φ t) := by
  refine ⟨hψ.continuous.sub hφ.continuous, fun x t => ?_⟩
  simpa only [inner_sub_right, mul_sub] using! (hψ.derivative x t).sub (hφ.derivative x t)

variable [CompleteSpace H]

/-- For any initial state the spectral evolution satisfies the scalar
Schrödinger equation on every test subdomain. -/
theorem evolve (h : Hbar) (sa : IsSelfAdjoint A) (hle : T ≤ A) (u : H) :
    WeakSolution h T (fun t => Spectral.evolve A sa h t u) := by
  refine ⟨Spectral.strong_continuity A sa h u, fun x t => ?_⟩
  let y := Submodule.inclusion hle.1 x
  let V := Dynamics.ofHamiltonian h A sa
  have hs (s : ℝ) (v : H) : ⟪Spectral.evolve A sa h (-s) v, u⟫_ℂ =
      ⟪v, Spectral.evolve A sa h s u⟫_ℂ := by
    change ⟪V.U (-s) v, u⟫_ℂ = ⟪v, V.U s u⟫_ℂ
    rw [← V.inner s (V.U (-s) _), V.cancel']
  have hd := Spectral.derivative A sa h y (-t)
  rw [Spectral.intertwines] at hd
  have hr := hd.scomp t (hasDerivAt_id' t).neg
  rw [neg_one_smul, neg_div, neg_smul, neg_neg] at hr
  have hi := hr.inner ℂ (hasDerivAt_const t u)
  simp only [Function.comp_apply, inner_zero_right, zero_add, inner_smul_left, map_div₀,
    Complex.conj_I, Complex.conj_ofReal, hs] at hi
  rw [LinearPMap.apply_comp_inclusion hle x]
  exact hi

/-- The oriented primitive of a weak solution is always in the adjoint
domain, and its image is determined by the two endpoints. -/
theorem integrated (hψ : WeakSolution h T ψ) (hd : T.HasDenseDomain) (t : ℝ) :
    ∃ ht : (∫ s in (0 : ℝ)..t, ψ s) ∈ T.adjoint.domain,
      T.adjoint ⟨_, ht⟩ = (Complex.I * (h.val : ℂ)) • (ψ t - ψ 0) := by
  have hh : (h.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.ne'
  have hunit : (Complex.I * (h.val : ℂ)) * (-Complex.I / (h.val : ℂ)) = 1 := by
    field_simp
    simp
  have htest (x : T.domain) : ⟪(Complex.I * (h.val : ℂ)) • (ψ t - ψ 0), (x : H)⟫_ℂ =
      ⟪∫ s in (0 : ℝ)..t, ψ s, T x⟫_ℂ := by
    have hc : Continuous (fun s => (-Complex.I / (h.val : ℂ)) * ⟪T x, ψ s⟫_ℂ) :=
      continuous_const.mul (continuous_const.inner hψ.continuous)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hψ.derivative x r) (hc.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_const_mul] at he
    rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) (∫ s in (0 : ℝ)..t, ψ s)]
    congr 1
    rw [inner_smul_right, inner_sub_right, ← he, ← mul_assoc, hunit, one_mul]
    exact (innerSL ℂ (T x)).intervalIntegral_comp_comm (hψ.continuous.intervalIntegrable 0 t)
  have hm := LinearPMap.mem_adjoint_domain_of_exists (T := T) _ ⟨_, htest⟩
  exact ⟨hm, LinearPMap.adjoint_apply_eq hd ⟨_, hm⟩ htest⟩

private theorem primitive_derivative (hc : Continuous ψ) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, ψ s) (ψ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Time integration upgrades a weak solution with zero initial value
to a strong solution for the adjoint generator. -/
theorem integrated_strong (hψ : WeakSolution h T ψ) (hd : T.HasDenseDomain) (h₀ : ψ 0 = 0) :
    Spectral.IsSolution h T.adjoint (fun t => ∫ s in (0 : ℝ)..t, ψ s) := by
  choose hm he using hψ.integrated hd
  refine ⟨hm, fun t => ?_⟩
  have hh : (h.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.ne'
  have hunit : -Complex.I / (h.val : ℂ) * (Complex.I * (h.val : ℂ)) = 1 := by
    field_simp
    simp
  rw [he t, h₀, sub_zero, smul_smul, hunit, one_smul]
  exact primitive_derivative hψ.continuous t

/-- Weak uniqueness holds with tests restricted to an essentially
self-adjoint operator, even when the trajectory never lies in its domain. -/
theorem unique (ht : T.IsEssentiallySelfAdjoint) (hψ : WeakSolution h T ψ)
    (hφ : WeakSolution h T φ) (h₀ : ψ 0 = φ 0) : ψ = φ := by
  have hs : IsSelfAdjoint T.adjoint := by
    rw [← ht.isUnbounded.adjoint_closure_eq_adjoint,
      LinearPMap.isSelfAdjoint_def.mp (LinearPMap.isEssentiallySelfAdjoint_def.mp ht)]
    exact LinearPMap.isEssentiallySelfAdjoint_def.mp ht
  have hδ := hψ.sub hφ
  have hi := hδ.integrated_strong ht.hasDenseDomain (sub_eq_zero.mpr h₀)
  have hz : Spectral.IsSolution h T.adjoint (fun _ => (0 : H)) := by
    refine ⟨fun _ => zero_mem _, fun t => ?_⟩
    change HasDerivAt (fun _ => (0 : H)) ((_ : ℂ) • T.adjoint 0) t
    rw [LinearPMap.map_zero, smul_zero]
    exact hasDerivAt_const t _
  have hzero := Spectral.solution_unique h _ (LinearPMap.IsSelfAdjoint.isSymmetric hs) hi hz
    (by simp)
  funext t
  have hd := primitive_derivative hδ.continuous t
  rw [hzero] at hd
  exact sub_eq_zero.mp (hd.unique (hasDerivAt_const t 0))

theorem existsUnique (h : Hbar) (ht : T.IsEssentiallySelfAdjoint) (u : H) :
    ∃! ψ : ℝ → H, WeakSolution h T ψ ∧ ψ 0 = u := by
  have hs := LinearPMap.isEssentiallySelfAdjoint_def.mp ht
  have hψ := evolve h hs T.le_closure u
  have h₀ : Spectral.evolve T.closure hs h 0 u = u := by simp
  exact ⟨_, ⟨hψ, h₀⟩, fun _ hφ => unique ht hφ.1 hψ (hφ.2.trans h₀.symm)⟩

end WeakSolution
end QM.WaveOperators
